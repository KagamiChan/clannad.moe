import { defineConfig } from 'vitest/config'

const corpus = 'scripts/test/planner-corpus.test.ts'
const compiler = 'scripts/test/planner-{ranking*,regeneration,labels}.test.ts'
const heavy = [
  'scripts/test/planner-transitions.test.ts',
  'scripts/test/planner-transitions-after-story.test.ts',
  'scripts/test/planner-transitions-school.test.ts',
  'scripts/test/planner-solver.test.ts',
  'scripts/test/planner-rewind.test.ts',
  'scripts/test/chapter-presentation.test.ts',
]
const count = 5

declare module 'vitest' {
  interface ProvidedContext {
    partition: { index: number; count: number }
  }
}

export default defineConfig({
  test: {
    environment: 'node',
    pool: 'forks',
    maxWorkers: '100%',
    execArgv: ['--max-semi-space-size=64'],
    experimental: { viteModuleRunner: false },
    testTimeout: 120_000,
    projects: [
      // Alphabetical queuing starts the expensive compiler, core, and corpus-0 through corpus-4 projects before unit.
      { extends: true, test: { name: 'compiler', include: [compiler] } },
      { extends: true, test: { name: 'core', include: heavy } },
      {
        extends: true,
        test: { name: 'unit', include: ['scripts/test/**/*.test.ts'], exclude: [compiler, corpus, ...heavy] },
      },
      // Vitest parallelizes files. Distribute independent sites and goals across the same worker pool.
      ...Array.from({ length: count }, (_, index) => ({
        extends: true as const,
        test: { name: 'corpus-' + index, include: [corpus], provide: { partition: { index, count } } },
      })),
    ],
  },
})
