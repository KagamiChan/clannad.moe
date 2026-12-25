import { syntheticGlobal } from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'

test('the installed worker controls the page and the app is installable', async ({ page, origin: url }) => {
  await page.goto('/en/guide/public/apr-14')
  await page.waitForFunction(() => !!navigator.serviceWorker.controller)
  const client = await page.context().newCDPSession(page)
  try {
    const manifest = await client.send('Page.getAppManifest')
    expect(manifest.url).toBe(url + '/manifest.webmanifest')
    expect(manifest.errors).toEqual([])
    expect((await client.send('Page.getInstallabilityErrors')).installabilityErrors).toEqual([])
  } finally {
    await client.detach()
  }

  const installation = await page.evaluate(async () => {
    const registration = await navigator.serviceWorker.ready
    const names = [
      '/icon-192.png',
      '/icon-512.png',
      '/icon-maskable-192.png',
      '/icon-maskable-512.png',
      '/apple-touch-icon.png',
    ]
    const sizes = await Promise.all(
      names.map(async (src) => {
        const image = new Image()
        image.src = src
        await image.decode()
        return [image.naturalWidth, image.naturalHeight]
      }),
    )
    return {
      worker: registration.active?.scriptURL,
      scope: registration.scope,
      sizes,
    }
  })
  expect(installation.worker).toBe(url + '/sw.js')
  expect(installation.scope).toBe(url + '/')
  expect(installation.sizes).toEqual([
    [192, 192],
    [512, 512],
    [192, 192],
    [512, 512],
    [180, 180],
  ])
})

test.describe('Offline browsing', () => {
  // Font slices first used offline fall back to system fonts.
  test.use({ expectedConsoleError: /^Failed to load resource: net::ERR_FAILED$/ })

  test('a visited chapter supports offline save imports and an unvisited page shows the fallback', async ({
    page,
    context,
    guide,
    companion,
  }) => {
    await page.goto('/en/guide/intro')
    await page.waitForFunction(() => !!navigator.serviceWorker.controller)
    await guide.gotoChapter('en', 'public/apr-14')
    await companion.openAchievements()
    await context.setOffline(true)

    const response = await page.reload()
    expect(response?.fromServiceWorker()).toBe(true)
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.openAchievements()
    await companion.open('progress')
    const fields = new Array<number>(120).fill(0)
    fields[0] = 11
    await companion.uploadSaves({
      name: 'offline.sav',
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(syntheticGlobal(fields)),
    })
    await companion.applySave()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')

    const fallback = await page.goto('/en/guide/misae')
    expect(fallback?.fromServiceWorker()).toBe(true)
    await expect(page.getByRole('heading', { name: 'You’re offline' })).toBeVisible()
  })
})
