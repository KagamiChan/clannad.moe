import manifestData from '../../data/manifest.json' with { type: 'json' }
import type { Manifest } from './types'

export const manifest = manifestData as Manifest
