import { test } from './fixtures.ts'
import { batchSize, chaptersFor, inspectChapters, saveHints, viewports } from './chart-layout-helpers.ts'

for (const { name, width, height, touch } of viewports) {
  test.describe(name, () => {
    test.use({ viewport: { width, height }, hasTouch: touch, isMobile: touch, deviceScaleFactor: 1 })
    for (const lang of ['zh', 'en', 'ja']) {
      const chapters = chaptersFor(lang, name)
      for (let start = 0; start < chapters.length; start += batchSize) {
        const batch = chapters.slice(start, start + batchSize)
        const range = `${start + 1}–${start + batch.length}`
        test(`${lang} chapter layouts ${range}`, async ({ guide }) => {
          test.slow()
          await inspectChapters(guide, lang, batch, saveHints, !touch)
        })
      }
    }
  })
}
