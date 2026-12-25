import { test, expect } from './fixtures.ts'
import { batchSize, chaptersFor, inspectChapters, saveHints, viewports } from './chart-layout-helpers.ts'

if (!saveHints) {
  for (const { name, width, height, touch } of viewports) {
    test.describe(name, () => {
      test.use({ viewport: { width, height }, hasTouch: touch, isMobile: touch, deviceScaleFactor: 1 })
      for (const lang of ['zh', 'en', 'ja']) {
        const chapters = chaptersFor(lang, name)
        for (let start = 0; start < chapters.length; start += batchSize) {
          const batch = chapters.slice(start, start + batchSize)
          const range = `${start + 1}–${start + batch.length}`
          test(`${lang} save-point chapter layouts ${range}`, async ({ guide, page }) => {
            test.slow()
            await guide.gotoChapter(lang, 'intro')
            await guide.toggleSaveHints()
            if (touch) await page.locator('.site-header .menu').click()
            const markers = page.locator('.nav a:has([data-save-count])')
            await expect(markers.first()).toBeAttached()
            const marked = await markers.evaluateAll((links) =>
              links.map((link) => (link as HTMLAnchorElement).pathname.split('/guide/')[1]),
            )
            await inspectChapters(
              guide,
              lang,
              batch.filter((id) => marked.includes(id)),
              true,
              !touch,
              { reusePage: true },
            )
          })
        }
      }
    })
  }
}
