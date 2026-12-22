import type { NeutralComment } from '@clannad/core/types'
import type { Check } from '../planner/validate-fields.ts'
import { readdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { parseSync, Visitor } from 'oxc-parser'

export function validateUi(root: string, messages: Record<string, unknown>) {
  const errors: string[] = []
  const sources = readdirSync(join(root, 'src'), { recursive: true, encoding: 'utf8' }).map(
    (path) => 'src/' + path.replaceAll('\\', '/'),
  )
  for (const file of [...readdirSync(root).filter((name) => name.endsWith('.ts')), ...sources]) {
    if (!/\.tsx?$/.test(file) || /^src\/(paraglide|generated)\/|\.(stories|test)\.|\.d\.ts$/.test(file)) continue
    const source = readFileSync(join(root, file), 'utf8')
    for (const [, id] of source.matchAll(/\bm\.([a-z0-9_]+)\s*\(/g)) {
      if (!messages[id]) errors.push(`missing UI message ${id} referenced by ${file}`)
    }
    const { program, errors: diagnostics } = parseSync(file, source)
    if (diagnostics.length) throw Error(file + ': ' + diagnostics[0].message)
    let labels: number | undefined
    new Visitor({
      VariableDeclarator({ id, init }) {
        if (file === 'src/i18n.ts' && id.type === 'Identifier' && id.name === 'LANGUAGE_LABELS') labels = init?.start
      },
      ObjectExpression(node) {
        if (node.start === labels) return
        const keys = new Set(
          node.properties.flatMap((property) => {
            if (property.type !== 'Property') return []
            const { key } = property
            if (key.type === 'Identifier') return [key.name]
            if (key.type === 'TemplateLiteral' && !key.expressions.length) return [key.quasis[0].value.cooked]
            return key.type === 'Literal' && typeof key.value === 'string' ? [key.value] : []
          }),
        )
        if (
          (keys.has('zh-CN') || keys.has('zh')) &&
          keys.has('en') &&
          keys.has('ja') &&
          !node.properties.every(
            (p) =>
              p.type === 'Property' &&
              ['ArrowFunctionExpression', 'CallExpression', 'ImportExpression'].includes(p.value.type) &&
              source.slice(p.value.start, p.value.end).includes('import('),
          )
        ) {
          const line = source.slice(0, node.start).split(/\r\n|[\n\r\u2028\u2029]/).length
          errors.push(`inline locale copy at ${file}:${line}`)
        }
      },
    }).visit(program)
  }
  return errors
}

export function matchesMenuTitle(lang: string, title: string, source: string): boolean {
  if (!title || !source) return false
  return lang === 'en' ? title.toLowerCase().endsWith(source.toLowerCase()) : title.endsWith(source)
}

export function checkCommonRouteConditionTitle(lang: string, title: string, check: Check, sourceTitle?: string) {
  if (lang === 'en') {
    check(!/^\d{1,2}(?:st|nd|rd|th)\b/i.test(title), `uses ordinal date prefix: ${title}`)
    if (/^April \d{1,2}\b/i.test(title)) {
      check(
        /^April \d{1,2}(?: (?:or|and) \d{1,2})?: [A-Z]/.test(title),
        `invalid English date prefix or post-colon casing: ${title}`,
      )
    }
    if (/^(?:Morning|Noon|Lunch):/i.test(title)) {
      check(/^(?:Morning|Noon|Lunch): [A-Z]/.test(title), `invalid English time prefix or post-colon casing: ${title}`)
    }
    if (sourceTitle) {
      check(
        title === sourceTitle || title.endsWith(': ' + sourceTitle),
        `must preserve menu title casing after prefix: ${title}`,
      )
    }
  } else if (lang === 'zh') {
    check(!/^\d{1,2}月\d{1,2}日/.test(title), `uses month prefix on Common Route condition: ${title}`)
    check(
      !/^(?:\d{1,2}日(?:[或和]\d{1,2}日)?|上午|中午)(?:[:：,]|\s)/.test(title),
      `invalid Chinese date/time prefix separator: ${title}`,
    )
  } else if (lang === 'ja') {
    check(!/^\d{1,2}月\d{1,2}日/.test(title), `uses month prefix on Common Route condition: ${title}`)
    check(!/^\d{1,2}日か\d{1,2}日[、：:]/.test(title), `uses か instead of または in Japanese date prefix: ${title}`)
    check(
      !/^(?:\d{1,2}日(?:(?:または|と|か)\d{1,2}日)?|朝|午前|正午|昼休み)[:：]/.test(title),
      `uses colon instead of 、 in Japanese date/time prefix: ${title}`,
    )
  }
}

export function hasJapaneseCornerBrackets(text: string): boolean {
  return /[「」]/.test(text)
}

export function checkCommentTemplates(
  comment: NeutralComment,
  values: Record<string, string>,
  check: Check,
  options?: { forbidQuotedNodeChips?: boolean },
) {
  const refs = comment.selectRefs ?? []
  const used = new Set<number>()
  const ids = [
    comment.selectId,
    comment.cautionId,
    comment.eventNoteId,
    ...comment.optionGroups.map((group) => group.eventNoteId),
    ...(comment.rules?.map((rule) => rule.textId) ?? []),
  ]
  for (const id of ids) {
    if (!id) continue
    const template = values[id]
    check(typeof template === 'string', `missing comment template ${id}`)
    if (typeof template !== 'string') continue
    if (comment.rules?.some((rule) => rule.textId === id)) check(!!template.trim(), `empty rule ${id}`)
    for (const match of template.matchAll(/\{(\d+)\}/g)) {
      const index = Number(match[1])
      used.add(index)
      check(index < refs.length, `${id} placeholder {${index}} out of range`)
    }
    if (options?.forbidQuotedNodeChips) {
      for (const match of template.matchAll(
        /(?:"\{(\d+)\}"|“\{(\d+)\}”|'\{(\d+)\}'|‘\{(\d+)\}’|「\{(\d+)\}」|『\{(\d+)\}』)/g,
      )) {
        const index = Number(match[1] ?? match[2] ?? match[3] ?? match[4] ?? match[5] ?? match[6])
        if (refs[index]?.kind === 'node') {
          check(false, `${id} wraps node chip {${index}} in quotation marks`)
        }
      }
    }
    check(!/[<>{}]/.test(template.replace(/\{\d+\}/g, '')), `${id} contains stray markup`)
    for (const match of template.matchAll(
      /请参见「([^」]+)」路线攻略|Continue in the (.+?) route guide|「([^」]+)」ルートを参照/g,
    )) {
      const token = (match[1] ?? match[2] ?? match[3]).match(/^\{(\d+)\}$/)
      check(token && refs[Number(token[1])]?.kind === 'route', `${id} contains an unlinked route guide`)
    }
  }
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops selectRefs[${i}]`)
}
