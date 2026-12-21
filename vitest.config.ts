import { defineConfig } from 'vitest/config'

const corpus = 'scripts/test/planner-corpus.test.ts'
const compiler = 'scripts/test/planner-{ranking,regeneration,labels}.test.ts'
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
      // Vitest queues projects by name. Start the expensive full builds and corpus scans first.
      { extends: true, test: { name: 'compiler', include: [compiler] } },
      { extends: true, test: { name: 'unit', include: ['scripts/test/**/*.test.ts'], exclude: [compiler, corpus] } },
      // Vitest parallelizes files. Distribute independent sites and goals across the same worker pool.
      ...Array.from({ length: count }, (_, index) => ({
        extends: true as const,
        test: { name: 'corpus-' + index, include: [corpus], provide: { partition: { index, count } } },
      })),
    ],
  },
})
