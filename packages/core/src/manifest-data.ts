import manifestData from '../../../data/manifest.json' with { type: 'json' }
import saveBindings from '../../../data/save-bindings.json' with { type: 'json' }
import type { Manifest } from './types.ts'

export const manifest = manifestData as Manifest
export const counterFlags: ReadonlySet<number> = new Set(
  saveBindings.clears.filter((c) => c.kind === 'counter').map((c) => c.flag),
)
