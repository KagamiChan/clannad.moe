import type { NeutralComment } from '@clannad/core/types'
import type { Check } from '../planner/validate-fields.ts'
import { readdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import ts from 'typescript'

export function validateUi(root: string, messages: Record<string, unknown>) {
  const errors: string[] = []
  const sources = readdirSync(join(root, 'src'), { recursive: true, encoding: 'utf8' })
    .map(path => 'src/' + path.replaceAll('\\', '/'))
  for (const file of [...readdirSync(root).filter(name => name.endsWith('.ts')), ...sources]) {
    if (!/\.tsx?$/.test(file) || /^src\/(paraglide|generated)\/|\.(stories|test)\.|\.d\.ts$/.test(file)) continue
    const source = readFileSync(join(root, file), 'utf8')
    for (const [, id] of source.matchAll(/\bm\.([a-z0-9_]+)\s*\(/g)) {
      if (!messages[id]) errors.push(`missing UI message ${id} referenced by ${file}`)
    }
    const tree = ts.createSourceFile(file, source, ts.ScriptTarget.Latest, true)
    function visit(node: ts.Node) {
      if (ts.isObjectLiteralExpression(node)) {
        const keys = new Set(node.properties.flatMap(property => {
          if (!ts.isPropertyAssignment(property)) return []
          const key = ts.isComputedPropertyName(property.name) ? property.name.expression : property.name
          return ts.isIdentifier(key) || ts.isStringLiteralLike(key) ? [key.text] : []
        }))
        const autonyms = file === 'src/i18n.ts' && ts.isVariableDeclaration(node.parent) &&
          node.parent.name.getText(tree) === 'LANGUAGE_LABELS'
        if (!autonyms && (keys.has('zh-CN') || keys.has('zh')) && keys.has('en') && keys.has('ja') &&
          !node.properties.every(p => ts.isPropertyAssignment(p) &&
            (ts.isArrowFunction(p.initializer) || ts.isCallExpression(p.initializer)) && p.initializer.getText(tree).includes('import('))) {
          errors.push(`inline locale copy at ${file}:${tree.getLineAndCharacterOfPosition(node.getStart(tree)).line + 1}`)
        }
      }
      ts.forEachChild(node, visit)
    }
    visit(tree)
  }
  return errors
}

export function matchesMenuTitle(lang: string, title: string, source: string): boolean {
  if (!title || !source) return false
  return lang === 'en'
    ? title.toLowerCase().endsWith(source.toLowerCase())
    : title.endsWith(source)
}

export function checkCommentTemplates(comment: NeutralComment, values: Record<string, string>, check: Check) {
  const refs = comment.selectRefs ?? []
  const used = new Set<number>()
  const ids = [comment.selectId, comment.cautionId, comment.eventNoteId,
    ...comment.optionGroups.map(group => group.eventNoteId), ...comment.rules?.map(rule => rule.textId) ?? []]
  for (const id of ids) {
    if (!id) continue
    const template = values[id]
    check(typeof template === 'string', `missing comment template ${id}`)
    if (typeof template !== 'string') continue
    if (comment.rules?.some(rule => rule.textId === id)) check(!!template.trim(), `empty rule ${id}`)
    for (const match of template.matchAll(/\{(\d+)\}/g)) {
      const index = Number(match[1])
      used.add(index)
      check(index < refs.length, `${id} placeholder {${index}} out of range`)
    }
    check(!/[<>{}]/.test(template.replace(/\{\d+\}/g, '')), `${id} contains stray markup`)
    for (const match of template.matchAll(/请参见「([^」]+)」路线攻略|Continue in the (.+?) route guide|「([^」]+)」ルートを参照/g)) {
      const token = (match[1] ?? match[2] ?? match[3]).match(/^\{(\d+)\}$/)
      check(token && refs[Number(token[1])]?.kind === 'route', `${id} contains an unlinked route guide`)
    }
  }
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops selectRefs[${i}]`)
}
