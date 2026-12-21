import manifestData from '../../../data/manifest.json' with { type: 'json' }
import type { Manifest } from './types.ts'

export const manifest = manifestData as Manifest
