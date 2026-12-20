import { readdirSync, readFileSync } from 'node:fs'
import ts from 'typescript'

const assets = new URL('../web/dist/client/assets/', import.meta.url)
const chunks = readdirSync(assets, { recursive: true, encoding: 'utf8' }).filter(file => file.endsWith('.js'))
if (!chunks.length) throw Error('Expected built client JavaScript chunks')
const buildOnly = /\b(?:historyDiagram|schoolTransfers|saveDiagram|historyWrites|historySets|verifyForks|deriveSavePoints|unset)\b/
for (const file of chunks) {
  const source = readFileSync(new URL(file, assets), 'utf8')
  if (!buildOnly.test(source)) continue
  // A CSS validator also matches "unset" in a regular expression.
  function visit(node: ts.Node) {
    if ((ts.isIdentifier(node) || ts.isStringLiteral(node)) && buildOnly.test(node.text))
      throw Error('Build-only symbol ' + node.text + ' in ' + file)
    ts.forEachChild(node, visit)
  }
  visit(ts.createSourceFile(file, source, ts.ScriptTarget.Latest))
}
console.log('Checked ' + chunks.length + ' client chunks for build-only history code')
