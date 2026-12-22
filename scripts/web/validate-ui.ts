import type { NeutralComment } from '@clannad/core/types'
import type { Check } from '../planner/validate-fields.ts'
import { readdirSync, readFileSync } from 'node:fs'
import { basename, join } from 'node:path'
import { parseSync, Visitor } from 'oxc-parser'

const UI_KEY_RE = /^ui_[a-z0-9_]+$/

export function validateUi(roots: string | readonly string[], messages: Record<string, unknown>) {
  const errors: string[] = []
  const referenced = new Set<string>()
  const entries =
    typeof roots === 'string' ? ([['', roots]] as const) : roots.map((root) => [basename(root) + '/', root] as const)

  for (const [prefix, root] of entries) {
    const sources = readdirSync(join(root, 'src'), { recursive: true, encoding: 'utf8' }).map(
      (path) => 'src/' + path.replaceAll('\\', '/'),
    )
    for (const file of [...readdirSync(root).filter((name) => name.endsWith('.ts')), ...sources]) {
      if (!/\.tsx?$/.test(file) || /^src\/(paraglide|generated)\/|\.(stories|test)\.|\.d\.ts$/.test(file)) continue
      const source = readFileSync(join(root, file), 'utf8')
      const label = prefix + file
      const { program, errors: diagnostics } = parseSync(file, source)
      if (diagnostics.length) throw Error(label + ': ' + diagnostics[0].message)
      let labels: number | undefined
      new Visitor({
        VariableDeclarator({ id, init }) {
          if (file === 'src/i18n.ts' && id.type === 'Identifier' && id.name === 'LANGUAGE_LABELS') labels = init?.start
        },
        MemberExpression(node) {
          if (
            node.computed ||
            node.object.type !== 'Identifier' ||
            node.object.name !== 'm' ||
            node.property.type !== 'Identifier'
          )
            return
          const id = node.property.name
          if (!UI_KEY_RE.test(id)) return
          referenced.add(id)
          if (!messages[id]) errors.push(`missing UI message ${id} referenced by ${label}`)
        },
        CallExpression(node) {
          if (
            node.callee.type !== 'MemberExpression' ||
            node.callee.computed ||
            node.callee.object.type !== 'Identifier' ||
            node.callee.object.name !== 'm' ||
            node.callee.property.type !== 'Identifier'
          )
            return
          const id = node.callee.property.name
          if (UI_KEY_RE.test(id) || !/^[a-z0-9_]+$/.test(id)) return
          referenced.add(id)
          if (!messages[id]) errors.push(`missing UI message ${id} referenced by ${label}`)
        },
        Literal(node) {
          if (typeof node.value === 'string' && UI_KEY_RE.test(node.value)) referenced.add(node.value)
        },
        TemplateLiteral(node) {
          if (node.expressions.length) return
          const value = node.quasis[0]?.value.cooked
          if (value && UI_KEY_RE.test(value)) referenced.add(value)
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
            errors.push(`inline locale copy at ${label}:${line}`)
          }
        },
      }).visit(program)
    }
  }

  for (const key of Object.keys(messages)) {
    if (key === '$schema') continue
    if (!referenced.has(key)) errors.push(`unused UI message ${key}`)
  }

  return errors
}

export function matchesMenuTitle(lang: string, title: string, source: string): boolean {
  if (!title || !source) return false
  return lang === 'en' ? title.toLowerCase().endsWith(source.toLowerCase()) : title.endsWith(source)
}

export function checkCommentTemplates(comment: NeutralComment, values: Record<string, string>, check: Check) {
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
