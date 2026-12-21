import { fileURLToPath } from 'node:url'
import { normalizePath, type Plugin } from 'vite'

const scripts = normalizePath(fileURLToPath(new URL('../../scripts/', import.meta.url)))
const history = normalizePath(fileURLToPath(new URL('../core/src/history-sets.ts', import.meta.url)))

export function checkHistoryExports(names: string[]) {
  for (const name of names) {
    if (name !== 'historyMasks') throw Error('Unexpected client history export: ' + name)
  }
}

export function clientBoundary(): Plugin {
  return {
    name: 'guide-client-boundary',
    apply: 'build',
    applyToEnvironment: environment => environment.name === 'client',
    generateBundle(_options, bundle) {
      for (const chunk of Object.values(bundle)) {
        if (chunk.type !== 'chunk') continue
        for (const [id, module] of Object.entries(chunk.modules)) {
          const file = normalizePath(id.split('?')[0])
          if (file.startsWith(scripts)) this.error('Build-only module in client chunk ' + chunk.fileName + ': ' + file)
          if (file === history) checkHistoryExports(module.renderedExports)
        }
      }
    },
  }
}
