import { execSync } from 'node:child_process'
import path from 'node:path'
import { cloudflare } from '@cloudflare/vite-plugin'
import mdx from '@mdx-js/rollup'
import remarkGfm from 'remark-gfm'
import tailwindcss from '@tailwindcss/vite'
import { tanstackStart } from '@tanstack/react-start/plugin/vite'
import react from '@vitejs/plugin-react'
import { defineConfig } from 'vite'
import { guideParaglide } from './vite-paraglide-plugin.ts'
import { ibmPlexFontDisplaySwap } from './vite-font-plugin.ts'
import { socialCards } from './vite-social-plugin.ts'
import { guideOffline } from './vite-offline-plugin.ts'

type MarkdownExtension = { transforms?: { name: string }[] }
type RemarkData = {
  micromarkExtensions?: { text?: Record<string, { name?: string }[]> }[]
  fromMarkdownExtensions?: (MarkdownExtension | MarkdownExtension[])[]
}

// GFM recognizes bare contacts both during tokenization and in a later tree transform.
function disableGfmAutolinks(this: { data(): unknown }) {
  const { micromarkExtensions, fromMarkdownExtensions } = this.data() as RemarkData
  const names = new Set(['wwwAutolink', 'protocolAutolink', 'emailAutolink'])
  for (const { text } of micromarkExtensions ?? []) {
    if (!text) continue
    for (const [code, constructs] of Object.entries(text)) {
      if (Array.isArray(constructs)) {
        text[code] = constructs.filter(({ name }) => !name || !names.has(name))
      }
    }
  }
  for (const extension of fromMarkdownExtensions?.flat() ?? []) {
    if (extension.transforms) {
      extension.transforms = extension.transforms.filter((fn) => fn.name !== 'transformGfmAutolinkLiterals')
    }
  }
}

function readBuildSha() {
  try {
    return (
      process.env.WORKERS_CI_COMMIT_SHA ||
      process.env.CF_PAGES_COMMIT_SHA ||
      process.env.GITHUB_SHA ||
      execSync('git rev-parse HEAD', { cwd: import.meta.dirname })
        .toString()
        .trim()
    )
  } catch {
    return ''
  }
}

function readBuildTime() {
  if (process.env.BUILD_TIME) return process.env.BUILD_TIME
  try {
    return execSync('git show -s --format=%cI HEAD', { cwd: import.meta.dirname, encoding: 'utf8' }).trim()
  } catch {
    return new Date().toISOString()
  }
}

const buildSha = readBuildSha()
const buildTime = readBuildTime()

export default defineConfig({
  define: {
    __BUILD_SHA__: JSON.stringify(buildSha),
    __BUILD_TIME__: JSON.stringify(buildTime),
  },
  resolve: {
    alias: {
      '@': path.resolve(import.meta.dirname, 'src'),
    },
  },
  plugins: [
    ibmPlexFontDisplaySwap(),
    guideOffline(),
    socialCards(),
    { ...mdx({ remarkPlugins: [remarkGfm, disableGfmAutolinks] }), enforce: 'pre' },
    // UI chrome is compiled from packages/web/messages/*.json into one catalog module
    // per locale. Route loaders import the catalog for the active URL prefix.
    guideParaglide(import.meta.dirname),
    tailwindcss(),
    cloudflare({ viteEnvironment: { name: 'ssr' } }),
    // Start always runs the router splitter. Keep loaders independent of the UI.
    tanstackStart({
      router: {
        routeTreeFileHeader: ['// @ts-nocheck', '// noinspection JSUnusedGlobalSymbols'],
        codeSplittingOptions: {
          defaultBehavior: [['loader'], ['component', 'errorComponent'], ['pendingComponent', 'notFoundComponent']],
        },
      },
    }),
    react(),
  ],
})
