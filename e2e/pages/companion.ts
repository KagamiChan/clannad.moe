import { expect, type Locator, type Page } from '@playwright/test'

export class CompanionPanel {
  readonly page: Page

  constructor(page: Page) {
    this.page = page
  }

  get trigger() {
    return this.page.locator('.companion-btn')
  }
  get panel() {
    return this.page.locator('.companion-panel')
  }
  get body() {
    return this.panel.locator('[data-sheet-body]')
  }
  get active() {
    return this.panel.locator('[data-active-target]')
  }
  get change() {
    return this.panel.locator('[data-change-target]')
  }
  get steps() {
    return this.panel.locator('[data-plan-step]')
  }
  get notes() {
    return this.panel.locator('[data-plan-notes]')
  }
  get status() {
    return this.panel.locator('.planner-panel [role=status]')
  }
  get achievements() {
    return this.panel.locator('[data-target-picker=achievement]')
  }
  get saveInput() {
    return this.panel.locator('.save-import input[accept=".sav"]')
  }
  orbInput() {
    return this.panel.locator('.orb-count input')
  }

  tab(name: 'plan' | 'progress') {
    return this.panel.locator(`[data-companion-tab="${name}"]`)
  }

  async open(tab?: 'plan' | 'progress') {
    if (!(await this.panel.isVisible())) await this.trigger.click()
    await expect(this.panel).toBeVisible()
    if (tab && (await this.tab(tab).getAttribute('aria-selected')) !== 'true') await this.tab(tab).click()
    if (tab === 'progress') await expect(this.orbInput()).toBeVisible()
  }

  async openChecklist() {
    const list = this.panel.locator('[data-plan-checklist]')
    await expect(list).toBeVisible()
    if (!(await list.evaluate((el: HTMLDetailsElement) => el.open))) await list.locator('> summary').click()
  }

  async openAchievements() {
    await this.open('plan')
    await this.panel.locator('[data-category=achievement]').click()
    await expect(this.achievements).toBeVisible()
  }

  target(id: string) {
    return this.panel.locator(`[data-pick-target="${id}"]`)
  }
  pickTarget(id: string) {
    return this.target(id).click()
  }
  selectHistory(menuId: string, value: string) {
    return this.panel.locator(`[data-plan-history="${menuId}"]`).selectOption(value)
  }

  uploadSaves(files: Parameters<Locator['setInputFiles']>[0]) {
    return this.saveInput.setInputFiles(files)
  }

  async applySave() {
    await this.panel.locator('[data-review-save]').click()
    await this.panel.locator('[data-apply-sync]').click()
    await expect(this.panel.locator('[data-review-save]')).not.toBeAttached()
  }

  async seedProgress(keys: string[]) {
    await this.page.evaluate((value) => localStorage.setItem('clannad:progress', JSON.stringify(value)), keys)
    await this.page.reload()
    await expect.poll(() => this.readProgress()).toEqual(keys)
  }

  readProgress(): Promise<string[]> {
    return this.page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress') || '[]'))
  }
}
