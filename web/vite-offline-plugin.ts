import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { build, type Plugin } from 'vite'
import { clientBoundary } from './vite-client-plugin.ts'

async function bundleWorker() {
  const result = await build({
    plugins: [clientBoundary()],
    configFile: false,
    publicDir: false,
    logLevel: 'warn',
    define: { 'process.env.NODE_ENV': '"production"' },
    build: {
      write: false,
      lib: { entry: fileURLToPath(new URL('./src/sw.ts', import.meta.url)), formats: ['iife'], name: 'GuideWorker' },
    },
  })
  const bundle = Array.isArray(result) ? result[0] : result
  if (!('output' in bundle)) throw new Error('Unexpected worker watch build')
  const { output } = bundle
  if (output.length !== 1 || output[0].type !== 'chunk') throw new Error('Expected a self-contained worker')
  return output[0].code
}

const publicRoot = new URL('./public/', import.meta.url)

export function guideOffline(): Plugin {
  return {
    name: 'guide-offline',
    apply: 'build',
    applyToEnvironment: environment => environment.name === 'client',
    async generateBundle() {
      const manifest = ['/offline.html', '/favicon.svg', '/favicon.ico'].map(url => ({
        url,
        revision: createHash('sha256').update(readFileSync(new URL('.' + url, publicRoot))).digest('hex'),
      }))
      this.emitFile({
        type: 'asset',
        fileName: 'sw.js',
        source: 'self.__SW_MANIFEST = ' + JSON.stringify(manifest) + ';\n' + await bundleWorker(),
      })
    },
  }
}
