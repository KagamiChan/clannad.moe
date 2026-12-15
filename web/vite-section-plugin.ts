import { readFileSync } from 'node:fs'
import type { Plugin } from 'vite'
import type { NeutralSection } from './src/types.ts'
import { liveChoiceNodes } from './src/localize-guide.ts'
import { formulaRefs } from './src/condition-formula.ts'
import { boundMenus, choiceParents, type MenuTable } from './src/menu-table.ts'

// Ship only the canonical references needed to render this chapter's chart.
export function guideSections(): Plugin {
  return {
    name: 'guide-sections',
    enforce: 'pre',
    transform(code, id) {
      const match = id.match(/^(.*\/data\/)locales\/([^/]+)\/sections\/(.+\.json)$/)
      if (!match) return
      const [, root, lang, file] = match
      const read = (path: string) => {
        this.addWatchFile(root + path)
        return JSON.parse(readFileSync(root + path, 'utf8'))
      }
      const section: NeutralSection = read('sections/' + file)
      const locale = 'locales/' + lang + '/'
      const index: Record<string, { sectionId: string; text: string }> = read(locale + 'node-index.json')
      const table: MenuTable = read('menus.json')
      const live = boundMenus(table).filter(menu => menu.role === 'live-choice')
      const choices = liveChoiceNodes(table)
      const sources = new Set(live.flatMap(menu => [menu.parentId, ...menu.choiceNodes]))
      const externalLabels: Record<string, { sectionId: string; text: string }> = {}
      const parents = choiceParents(table)
      const refs = new Set<string>()
      const choiceIds: string[] = []
      const choiceSources: string[] = []
      for (const { id, choiceRef, conditionRef, conditionFormula, jumps, comment } of section.nodes) {
        for (const ref of [conditionRef, choiceRef, ...jumps.map(jump => jump.target)]) {
          if (ref && ref.sectionId !== section.sectionId && index[ref.nodeId]) {
            externalLabels[ref.nodeId] = index[ref.nodeId]
          }
        }
        if (choices.has(id)) choiceIds.push(id)
        if (conditionRef && sources.has(conditionRef.nodeId)) choiceSources.push(conditionRef.nodeId)
        if (choiceRef) refs.add(choiceRef.nodeId)
        if (conditionFormula) {
          for (const { nodeId } of formulaRefs(conditionFormula)) {
            refs.add(nodeId)
            const parent = parents.get(nodeId)
            if (parent) refs.add(parent)
          }
        }
        for (const ref of comment?.selectRefs ?? []) if (ref.kind === 'node') refs.add(ref.nodeId)
        for (const group of comment?.optionGroups ?? []) {
          for (const choice of group.choices) if (choice.choiceRef) refs.add(choice.choiceRef.nodeId)
        }
      }
      const references = Object.fromEntries([...refs].map(key => [key, { ...index[key], parentId: parents.get(key) }]))
      const liveMenuIds = section.nodes.filter(node => live.some(menu => menu.parentId === node.id)).map(node => node.id)
      const data = { ...JSON.parse(code), liveMenuIds, references, externalLabels, choiceIds, choiceSources }
      return { code: JSON.stringify(data), map: null }
    },
  }
}
