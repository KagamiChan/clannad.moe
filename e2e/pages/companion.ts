import { mkdir, mkdtemp, copyFile, writeFile } from 'node:fs/promises'
import path from 'node:path'
import { syntheticGlobal } from '../../scripts/test/save-fixture.ts'
import { test, expect, type Page } from '@playwright/test'

export class CompanionPanel {
  readonly page: Page

  constructor(page: Page) {
    this.page = page
  }

  get trigger() {
    return this.page.locator('.companion-btn:visible, .guide-sidebar [data-companion-tab=plan]:visible')
  }
  async close() {
    const routes = this.page.locator('[data-companion-tab=routes]')
    if (await routes.isVisible()) await routes.click()
    else await this.trigger.click()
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
    return this.panel.locator('.save-import input[webkitdirectory]')
  }
  get orbSummary() {
    return this.panel.locator('[data-summary-orbs]')
  }

  tab(name: 'plan' | 'progress') {
    return this.panel.locator(`[data-companion-tab="${name}"]`)
  }

  async open(tab?: 'plan' | 'progress') {
    if (!(await this.panel.isVisible())) {
      const progress = this.page.locator('.guide-sidebar [data-companion-tab=progress]')
      if (tab === 'progress' && (await progress.isVisible())) await progress.click()
      else await this.trigger.click()
    }
    await expect(this.panel).toBeVisible()
    if (tab && (await this.tab(tab).getAttribute('aria-selected')) !== 'true') await this.tab(tab).click()
    if (tab === 'progress') await expect(this.orbSummary).toBeVisible()
  }

  async openCatalog() {
    const open = this.panel.locator('[data-open-catalog]')
    const categories = this.panel.locator('[data-category=ending]')
    await expect(open.or(categories)).toBeVisible()
    if (await open.isVisible()) await open.click()
    await expect(categories).toBeVisible()
  }

  async openChecklist() {
    const list = this.panel.locator('[data-plan-checklist]')
    await expect(list).toBeVisible()
    if (!(await list.evaluate((el: HTMLDetailsElement) => el.open))) await list.locator('> summary').click()
  }

  async openAchievements() {
    await this.open('plan')
    await this.openCatalog()
    await this.panel.locator('[data-category=achievement]').click()
    await expect(this.achievements).toBeVisible()
  }

  target(id: string) {
    return this.panel.locator(`[data-pick-target="${id}"]`)
  }
  async pickTarget(id: string) {
    await this.openCatalog()
    return this.target(id).click()
  }
  selectHistory(menuId: string, value: string) {
    return this.panel.locator(`[data-plan-history="${menuId}"]`).selectOption(value)
  }

  async uploadSaves(file: string | { name: string; mimeType: string; buffer: Buffer }) {
    const root = test.info().outputDir
    await mkdir(root, { recursive: true })
    const folder = await mkdtemp(path.join(root, 'savedata-'))
    if (typeof file === 'string') await copyFile(file, path.join(folder, path.basename(file)))
    else await writeFile(path.join(folder, file.name), file.buffer)
    await this.saveInput.setInputFiles(folder)
  }

  uploadGlobal(name: string, fields: number[]) {
    return this.uploadSaves({
      name,
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(syntheticGlobal(fields)),
    })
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
