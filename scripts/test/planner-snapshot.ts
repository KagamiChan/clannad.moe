import { readFileSync } from 'node:fs'
import type { PlannerData } from '@clannad/core/planner-types'

export const data: PlannerData = JSON.parse(readFileSync('packages/web/src/generated/planner-data.json', 'utf8'))
