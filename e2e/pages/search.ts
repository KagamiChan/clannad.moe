import { expect, type Page } from '@playwright/test'

export class SearchDialog {
  readonly page: Page

  constructor(page: Page) {
    this.page = page
  }

  get input() {
    return this.page.getByRole('dialog').locator('input[role=combobox]')
  }
  get results() {
    return this.page.locator('.results')
  }
  get options() {
    return this.results.getByRole('option')
  }
  open() {
    return this.page.locator('button.search').click()
  }
  query(text: string) {
    return this.input.fill(text)
  }

  async pick(nodeId: string, name: RegExp) {
    await this.results.getByRole('option', { name }).first().click()
    await expect(this.page).toHaveURL((url) => url.searchParams.get('node') === nodeId)
  }
}
