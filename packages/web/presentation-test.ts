import path from 'node:path'
import { createServer, type PluginOption } from 'vite'
import { guideParaglide } from './vite-paraglide-plugin.ts'
import { createElement, type ComponentType } from 'react'
import { renderToStaticMarkup } from 'react-dom/server'
import { createMemoryHistory, createRootRoute, createRouter, RouterContextProvider } from '@tanstack/react-router'

export function presentationServer(plugins: PluginOption[] = []) {
  const root = import.meta.dirname
  return createServer({
    root,
    configFile: false,
    appType: 'custom',
    resolve: { alias: { '@': path.resolve(root, 'src') } },
    server: { middlewareMode: true, hmr: false, ws: false, watch: null },
    optimizeDeps: { noDiscovery: true },
    plugins: [guideParaglide(root), ...plugins],
  })
}

const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory({ initialEntries: ['/'] }) })

export function renderSurface<P extends object>(component: ComponentType<P>, props: P) {
  return renderToStaticMarkup(
    createElement(RouterContextProvider, { router, children: createElement(component, props) }),
  )
}
