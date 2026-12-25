import { test } from 'vitest'
import {
  assertReversingRankingPreservesFeasibility,
  partitionReversingRankingTargets,
} from './planner-reversing-ranking-helper.ts'

test('reversing ranking preserves feasibility across school-life targets and starting states (part 2)', () => {
  assertReversingRankingPreservesFeasibility(partitionReversingRankingTargets().schoolHalves[1])
})
