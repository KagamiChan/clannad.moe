import { fileURLToPath } from 'node:url'
import { createServer } from 'vite'
import { paraglideVitePlugin } from '@inlang/paraglide-js'
import { guideSections } from './vite-section-plugin.ts'
import { guidePlannerData } from './vite-planner-plugin.ts'
import { createElement, type ComponentType } from 'react'
import { renderToStaticMarkup } from 'react-dom/server'
import { createMemoryHistory, createRootRoute, createRouter, RouterContextProvider } from '@tanstack/react-router'

export function presentationServer() {
  const root = fileURLToPath(new URL('.', import.meta.url))
  return createServer({
    root, configFile: false, appType: 'custom',
    resolve: { alias: { '@': root + 'src' } },
    server: { middlewareMode: true, hmr: false, ws: false, watch: null },
    optimizeDeps: { noDiscovery: true },
    plugins: [guideSections(), guidePlannerData(), paraglideVitePlugin({
      project: root + 'project.inlang', outdir: root + 'src/paraglide',
      outputStructure: 'locale-modules', emitTsDeclarations: true,
    })],
  })
}

const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory({ initialEntries: ['/'] }) })

export function renderSurface<P extends object>(component: ComponentType<P>, props: P) {
  return renderToStaticMarkup(createElement(RouterContextProvider, { router, children: createElement(component, props) }))
}
