import { test } from 'vitest'
import {
  assertReversingRankingPreservesFeasibility,
  partitionReversingRankingTargets,
} from './planner-reversing-ranking-helper.ts'

test('reversing ranking preserves feasibility across after-story targets and starting states', () => {
  assertReversingRankingPreservesFeasibility(partitionReversingRankingTargets().afterStory)
})
