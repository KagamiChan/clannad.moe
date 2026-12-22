import start from '@tanstack/react-start/server-entry'
import { buildCacheVersion } from './build-info'
import { createWorkerHandler, type WorkerExecutionContext } from './worker-cache'

interface Env {
  ASSETS: { fetch(request: Request): Promise<Response> }
}

export default {
  fetch(request: Request, env: Env, ctx?: WorkerExecutionContext) {
    const handler = createWorkerHandler({
      fetchAsset: (req) => env.ASSETS.fetch(req),
      fetchStart: (req) => start.fetch(req),
      buildVersion: buildCacheVersion,
    })
    return handler(request, ctx)
  },
}
