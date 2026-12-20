import { fileURLToPath } from 'node:url'
import type { Plugin } from 'vite'
import { schemas } from '../scripts/validate-fields.ts'
import { readGuideJson } from '../scripts/guide-loader.ts'
import { checkSkipCauses } from '../scripts/validate-skip-causes.ts'
import { generateGraph, generatePlanner } from '../scripts/generate-planner.ts'

const id = 'virtual:guide-planner-data.js'
const skips = 'virtual:guide-skip-paths.js'
const resolvedId = '\0' + id
const dataRoot = fileURLToPath(new URL('../data/', import.meta.url))

export function guidePlannerData(): Plugin {
  let plannerPayload: string | undefined
  let skipPayload: string | undefined

  return {
    name: 'guide-planner-data',
    resolveId(source) {
      if (source === id || source === skips) return '\0' + source
    },
    load(source) {
      if (source === '\0' + skips) {
        if (skipPayload) return skipPayload
        const { graph, source: sections } = generateGraph()
        const causes = schemas.skipCauses.parse(readGuideJson('skip-causes.json'))
        const { paths } = checkSkipCauses(causes, sections, graph, (ok, message) => {
          if (!ok) throw Error(message)
        })
        skipPayload = 'export default ' + JSON.stringify(paths)
        return skipPayload
      }
      if (source === resolvedId) {
        plannerPayload ??= 'export default JSON.parse(' + JSON.stringify(JSON.stringify(generatePlanner())) + ')'
        return plannerPayload
      }
    },
    configureServer(server) {
      server.watcher.add(dataRoot)
      server.watcher.on('all', (event, file) => {
        if (!['add', 'change', 'unlink'].includes(event) || !file.startsWith(dataRoot)) return
        const relative = file.slice(dataRoot.length).split('\\').join('/')
        if (!/^(?:manifest\.json|save-bindings\.json|menus\.json|skip-causes\.json|sections\/.+\.json|locales\/en\/sections\/.+\.json)$/.test(relative)) return
        plannerPayload = undefined
        skipPayload = undefined
        for (const environment of Object.values(server.environments)) {
          for (const key of [resolvedId, '\0' + skips]) {
            const module = environment.moduleGraph.getModuleById(key)
            if (module) environment.moduleGraph.invalidateModule(module)
          }
        }
        server.ws.send({ type: 'full-reload', path: '*' })
      })
    },
  }
}
