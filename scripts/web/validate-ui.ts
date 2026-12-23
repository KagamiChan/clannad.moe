import type { NeutralComment, NeutralNode } from '@clannad/core/types'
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

const EN_ABBREV_MONTH_RE = /\b(?:Jan|Feb|Mar|Apr|Jun|Jul|Aug|Sep|Oct|Nov|Dec)\s+\d{1,2}\b/
const EN_BARE_ORDINAL_RE = /(?:^|[·,]\s*)\d{1,2}(?:st|nd|rd|th):/
const EN_MIDDLE_DOT_DATE_RE =
  /\b(?:January|February|March|April|May|June|July|August|September|October|November|December|Jan|Feb|Mar|Apr|Jun|Jul|Aug|Sep|Oct|Nov|Dec)\s+\d{1,2}(?:\s+(?:recap|check))?\s*·/
const EN_LOWER_AFTER_COLON_RE = /:\s+[a-z]/
const JA_PREFIX_COLON_RE = /(?:\d+日|同棲編|学園編)：/
const JA_BARE_DAY_RE = /(?:^|[・、，\s])(?<!\d月)\d{1,2}日/
const ZH_SPACED_DATE_RE = /\d\s+月|月\s+\d|\d\s+日/
const ZH_PREFIX_COLON_RE = /(?:\d+日|同栖篇|学园篇)：/
const ZH_BARE_DAY_RE = /(?:^|[·、，\s])(?<!\d月)(?<!\d\s月)\d{1,2}日/

export function checkRouteTitleFormat(
  lang: 'zh' | 'en' | 'ja',
  text: string,
  kind: 'condition' | 'selection',
): string[] {
  const errors: string[] = []
  if (lang === 'en') {
    if (EN_ABBREV_MONTH_RE.test(text)) errors.push(`abbreviated English month in "${text}"`)
    if (EN_BARE_ORDINAL_RE.test(text)) errors.push(`bare ordinal date in "${text}"`)
    if (EN_MIDDLE_DOT_DATE_RE.test(text)) errors.push(`middle-dot date or recap separator in "${text}"`)
    if (kind === 'condition' && EN_LOWER_AFTER_COLON_RE.test(text))
      errors.push(`lowercase post-colon condition label in "${text}"`)
  } else if (lang === 'ja') {
    if (JA_PREFIX_COLON_RE.test(text)) errors.push(`full-width colon on Japanese date or arc prefix in "${text}"`)
    if (JA_BARE_DAY_RE.test(text)) errors.push(`bare day prefix without month in "${text}"`)
  } else if (lang === 'zh') {
    if (ZH_SPACED_DATE_RE.test(text)) errors.push(`spaces around 月 or 日 in "${text}"`)
    if (ZH_PREFIX_COLON_RE.test(text)) errors.push(`full-width colon on Chinese date or arc prefix in "${text}"`)
    if (ZH_BARE_DAY_RE.test(text)) errors.push(`bare day prefix without month in "${text}"`)
  }
  return errors
}

function checkTemplatePlaceholders(id: string, template: string, refCount: number, used: Set<number>, check: Check) {
  for (const match of template.matchAll(/\{(\d+)\}/g)) {
    const index = Number(match[1])
    used.add(index)
    check(index < refCount, `${id} placeholder {${index}} out of range`)
  }
  check(!/[<>{}]/.test(template.replace(/\{\d+\}/g, '')), `${id} contains stray markup`)
}

export interface UnlinkedRefTargets {
  routes: ReadonlyArray<{ routeId: string; label: string }>
  endings: ReadonlyArray<string>
}

export interface UnlinkedRefContext {
  selfRoute: string
  selfEnding?: string
}

function normalizeUnlinkedText(lang: 'zh' | 'en' | 'ja', text: string): string {
  return lang === 'en' ? text.replaceAll("'", '’').toLowerCase() : text
}

export function commentTemplateIds(comment: NeutralComment): string[] {
  return [
    comment.selectId,
    comment.cautionId,
    comment.eventNoteId,
    ...comment.optionGroups.map((group) => group.eventNoteId),
    ...(comment.rules?.map((rule) => rule.textId) ?? []),
  ].filter((id): id is string => typeof id === 'string' && id.length > 0)
}

export function checkUnlinkedRouteOrEndingRefs(
  lang: 'zh' | 'en' | 'ja',
  id: string,
  template: string,
  targets: UnlinkedRefTargets,
  context: UnlinkedRefContext,
  check: Check,
) {
  let plain = normalizeUnlinkedText(lang, template.replace(/\{\d+\}/g, '\0'))
  if (context.selfEnding) {
    const self = normalizeUnlinkedText(lang, context.selfEnding)
    if (self) plain = plain.replaceAll(self, '\0')
  }
  for (const route of targets.routes) {
    if (route.routeId === context.selfRoute) continue
    const needle = normalizeUnlinkedText(lang, route.label)
    if (!needle || !plain.includes(needle)) continue
    check(false, `${id} has unlinked route reference "${route.label}" (bind route ${route.routeId} via {n})`)
    plain = plain.replaceAll(needle, '\0')
  }
  for (const label of targets.endings) {
    const needle = normalizeUnlinkedText(lang, label)
    if (!needle || !plain.includes(needle)) continue
    check(false, `${id} has unlinked ending reference "${label}" (bind ending node via {n})`)
    plain = plain.replaceAll(needle, '\0')
  }
}

export function checkCommentTemplates(comment: NeutralComment, values: Record<string, string>, check: Check) {
  const refs = comment.selectRefs ?? []
  const used = new Set<number>()
  for (const id of commentTemplateIds(comment)) {
    const template = values[id]
    check(typeof template === 'string', `missing comment template ${id}`)
    if (typeof template !== 'string') continue
    if (comment.rules?.some((rule) => rule.textId === id)) check(!!template.trim(), `empty rule ${id}`)
    checkTemplatePlaceholders(id, template, refs.length, used, check)
  }
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops selectRefs[${i}]`)
}

export function checkGuideNoteTemplate(
  endingMeta: NonNullable<NeutralNode['endingMeta']>,
  values: Record<string, string>,
  check: Check,
) {
  const refs = endingMeta.guideNoteRefs ?? []
  const used = new Set<number>()
  const id = endingMeta.guideNoteId
  const template = values[id]
  check(typeof template === 'string', `missing guideNote template ${id}`)
  if (typeof template !== 'string') return
  check(!!template.trim(), `empty guideNote ${id}`)
  checkTemplatePlaceholders(id, template, refs.length, used, check)
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops guideNoteRefs[${i}]`)
}

export function checkAsideTemplates(
  node: Pick<NeutralNode, 'asideNoteIds' | 'asideRefs'>,
  values: Record<string, string>,
  check: Check,
) {
  const refs = node.asideRefs ?? []
  const used = new Set<number>()
  for (const id of node.asideNoteIds) {
    const template = values[id]
    check(typeof template === 'string', `missing aside template ${id}`)
    if (typeof template !== 'string') continue
    checkTemplatePlaceholders(id, template, refs.length, used, check)
  }
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops asideRefs[${i}]`)
}
