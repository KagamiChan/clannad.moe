import { readdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import ts from 'typescript'

export function validateUi(root: string, messages: Record<string, unknown>) {
  const errors: string[] = []
  for (const path of readdirSync(root, { recursive: true, encoding: 'utf8' })) {
    const file = path.replaceAll('\\', '/')
    if (!/\.tsx?$/.test(file) || /^paraglide\/|\.(stories|test)\.|\.d\.ts$/.test(file)) continue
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
        const autonyms = file === 'i18n.ts' && ts.isVariableDeclaration(node.parent) &&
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
