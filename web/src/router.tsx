import { createRouter } from '@tanstack/react-router'
import { routeTree } from './routeTree.gen'

export function getRouter() {
  return createRouter({
    routeTree,
    defaultPreload: 'intent',
    defaultPreloadDelay: 60,
    defaultPreloadStaleTime: 30_000,
    defaultPendingMs: 250,
    defaultPendingMinMs: 200,
    scrollRestoration: true,
    trailingSlash: 'preserve',
  })
}
