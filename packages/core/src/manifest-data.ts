import manifestData from '../../../data/manifest.json' with { type: 'json' }
import saveBindings from '../../../data/save-bindings.json' with { type: 'json' }
import type { Manifest } from './types.ts'

export const manifest = manifestData as Manifest
export const counterFlags: ReadonlySet<number> = new Set(
  saveBindings.clears.filter((c) => c.kind === 'counter').map((c) => c.flag),
)
export const clearEndings: ReadonlyMap<number, readonly string[]> = new Map(
  saveBindings.clears
    .filter((c): c is typeof c & { endings: string[] } => Array.isArray(c.endings) && c.endings.length > 0)
    .map((c) => [c.flag, c.endings]),
)
