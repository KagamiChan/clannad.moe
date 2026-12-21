import { readdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

function checkHistoryExports(names: string[]) {
  for (const name of names) {
    if (name !== 'historyMasks') throw Error('Unexpected client history export: ' + name)
  }
}

const web = new URL('../../packages/web/', import.meta.url)
const assets = new URL('dist/client/assets/', web)
const chunks = readdirSync(assets, { recursive: true, encoding: 'utf8' }).filter(file => file.endsWith('.js'))
if (!chunks.length) throw Error('Expected built client JavaScript chunks')

// Also catch dependencies and exports that tree shaking removed from the bundle.
const config = ts.readConfigFile(fileURLToPath(new URL('tsconfig.json', web)), ts.sys.readFile)
if (config.error) throw Error(ts.flattenDiagnosticMessageText(config.error.messageText, '\n'))
const { fileNames, options } = ts.parseJsonConfigFileContent(config.config, ts.sys, fileURLToPath(web))
const program = ts.createProgram(fileNames, options)
for (const name of ['history-diagram', 'generate-planner', 'guide-loader']) {
  if (program.getSourceFile(fileURLToPath(new URL('../planner/' + name + '.ts', import.meta.url))))
    throw Error('Build-only dependency in web source graph: ' + name)
}
const checker = program.getTypeChecker()
const history = program.getSourceFile(fileURLToPath(new URL('../core/src/history-sets.ts', web)))!
checkHistoryExports(checker.getExportsOfModule(checker.getSymbolAtLocation(history)!).map(symbol => symbol.name))
console.log('Verified ' + chunks.length + ' client chunks and the web history module boundary')
