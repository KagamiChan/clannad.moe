import { fileURLToPath } from 'node:url'
import { build, createServer } from 'vite'
import { clientBoundary } from './vite-client-plugin.ts'
import { paraglideVitePlugin } from '@inlang/paraglide-js'
import { createElement, type ComponentType } from 'react'
import { renderToStaticMarkup } from 'react-dom/server'
import { createMemoryHistory, createRootRoute, createRouter, RouterContextProvider } from '@tanstack/react-router'

export function buildClientFixture(source: string) {
  const entry = fileURLToPath(new URL('./src/client-fixture.ts', import.meta.url))
  return build({
    configFile: false, publicDir: false, logLevel: 'silent',
    plugins: [clientBoundary(), {
      name: 'client-fixture',
      resolveId: id => id === entry ? entry : null,
      load: id => id === entry ? source : null,
    }],
    build: { write: false, minify: true, rolldownOptions: { input: entry } },
  })
}

export function presentationServer() {
  const root = fileURLToPath(new URL('.', import.meta.url))
  return createServer({
    root, configFile: false, appType: 'custom',
    resolve: { alias: { '@': root + 'src' } },
    server: { middlewareMode: true, hmr: false, ws: false, watch: null },
    optimizeDeps: { noDiscovery: true },
    plugins: [paraglideVitePlugin({
      project: root + 'project.inlang', outdir: root + 'src/paraglide',
      outputStructure: 'locale-modules', emitTsDeclarations: true,
    })],
  })
}

const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory({ initialEntries: ['/'] }) })

export function renderSurface<P extends object>(component: ComponentType<P>, props: P) {
  return renderToStaticMarkup(createElement(RouterContextProvider, { router, children: createElement(component, props) }))
}
