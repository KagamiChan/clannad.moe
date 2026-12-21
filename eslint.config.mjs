import js from '@eslint/js'
import { defineConfig, globalIgnores } from 'eslint/config'
import reactHooks from 'eslint-plugin-react-hooks'
import tseslint from 'typescript-eslint'

export default defineConfig(
  globalIgnores([
    '**/dist/**',
    '**/storybook-static/**',
    '**/.wrangler/**',
    'test-results/**',
    'playwright-report/**',
    'guidebook/**',
    'archive/**',
    'packages/web/src/paraglide/**',
    'packages/web/src/generated/**',
    'packages/web/src/routeTree.gen.ts',
  ]),
  js.configs.recommended,
  tseslint.configs.recommended,
  {
    files: ['packages/web/src/**/*.{ts,tsx}', 'packages/web/.storybook/**/*.{ts,tsx}'],
    ignores: ['packages/web/src/sw.ts'],
    plugins: { 'react-hooks': reactHooks },
    rules: {
      // Keep the two hook correctness rules without opting into the
      // React Compiler preset rules.
      'react-hooks/rules-of-hooks': 'error',
      'react-hooks/exhaustive-deps': 'warn',
    },
  },
)
