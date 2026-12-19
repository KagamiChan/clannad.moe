type PhysicalMenu = {
  scene: string
  menuLine: number
  promptId?: string
  visibility?: 'hidden'
  variants?: {
    id: string
    partnerId: string
    promptId?: string
    active: boolean
    choices: { serial: string; index: number; line?: number | null; textId: string }[]
  }[]
  choices: {
    serial: string
    index: number
    extra?: boolean
    textId?: string
    outcome?: { kind: 'advance' | 'retry' | 'conditional-retry' | 'exit'; textId: string }
  }[]
}

type MenuBinding = {
  scriptMenuId: string
  parentId: string
  role: string
  noteId?: string
  variantNoteId?: string
  choiceNodes: (string | null)[]
  alternateScriptMenuIds?: string[]
  scope?: { scene: string; line: number; taken: boolean }
  dateWrites?: { scene: string; line: number }[]
  round?: { resetLine: number; count: number }
}

export type MenuTable = {
  menus: Record<string, PhysicalMenu>
  bindings: MenuBinding[]
  nodes: Record<string, { returnMenuId?: string; scriptNoteId?: string; menuRefs?: string[] }>
}

export function boundMenus(table: MenuTable) {
  return table.bindings.flatMap(binding => {
    const menu = table.menus[binding.scriptMenuId]
    if (menu.visibility === 'hidden') return []
    return [{
      ...menu,
      ...binding,
      choices: menu.choices.map(choice => ({ ...choice, nodeId: binding.choiceNodes[choice.index] })),
    }]
  })
}

export type BoundMenu = ReturnType<typeof boundMenus>[number]

export function choiceParents(table: MenuTable) {
  const parents = new Map<string, string>()
  for (const menu of boundMenus(table)) {
    if (menu.role !== 'live-choice') continue
    for (const choice of menu.choices) if (choice.nodeId) parents.set(choice.nodeId, menu.parentId)
  }
  return parents
}
