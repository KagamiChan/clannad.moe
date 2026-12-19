import { expect, type Page } from '@playwright/test'
import { waitForHydration } from '../helpers.ts'

export class GuidePage {
  readonly page: Page

  constructor(page: Page) {
    this.page = page
  }

  get drawer() {
    return this.page.locator('.drawer')
  }
  get reading() {
    return this.page.locator('.chapter-reading')
  }
  get shield() {
    return this.page.locator('.spoiler-btn')
  }
  get hints() {
    return this.page.locator('.save-hints-btn')
  }
  get language() {
    return this.page.locator('.lang select')
  }

  async gotoChapter(lang: string, section: string, node?: string) {
    await this.page.goto('/' + lang + '/guide/' + section + (node ? '?node=' + node : ''))
    await waitForHydration(this.page)
  }

  chartCard(id: string) {
    return this.page.locator(`[data-node="${id}"]`)
  }

  async openNode(id: string) {
    await this.chartCard(id).locator('.node-main').click()
    await expect(this.drawer).toBeVisible()
  }

  closeDrawer() {
    return this.drawer.locator('.close').click()
  }
  get back() {
    return this.drawer.getByRole('group').first().getByRole('button').first()
  }
  get forward() {
    return this.drawer.getByRole('group').first().getByRole('button').last()
  }
  toggleSpoilerShield() {
    return this.shield.click()
  }
  toggleSaveHints() {
    return this.hints.click()
  }
  openChapterReading() {
    return this.reading.locator('summary').click()
  }

  async switchLanguage(value: string) {
    await this.language.selectOption(value)
    await expect(this.page.locator('html')).toHaveAttribute('lang', value)
    await expect(this.language).toHaveValue(value)
    await waitForHydration(this.page)
  }
}
