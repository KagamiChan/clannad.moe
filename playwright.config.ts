import { defineConfig } from '@playwright/test'

const port = Number(process.env.PLAYWRIGHT_PORT ?? '4173')
const baseURL = 'http://127.0.0.1:' + port

export default defineConfig({
  testDir: './e2e',
  workers: process.env.CI ? 4 : undefined,
  fullyParallel: true,
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  reporter: [['dot'], ['html', { open: 'never' }]],
  use: {
    browserName: 'chromium',
    baseURL,
    viewport: { width: 1280, height: 800 },
    reducedMotion: 'reduce',
    trace: 'retain-on-failure',
    screenshot: 'only-on-failure',
  },
  webServer: {
    command: 'pnpm --filter web preview --host 127.0.0.1 --strictPort --port ' + port,
    url: baseURL + '/zh/guide/public/apr-14',
    reuseExistingServer: false,
    timeout: 60_000,
  },
  projects: [
    { name: 'http', testMatch: '**/http.spec.ts' },
    { name: 'browser', testIgnore: '**/{http,chart-layout,save}.spec.ts' },
    { name: 'chart', testMatch: '**/chart-layout.spec.ts' },
    { name: 'save', testMatch: '**/save.spec.ts' },
  ],
})
