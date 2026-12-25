import assert from 'node:assert/strict'
import fs from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { onTestFinished, test } from 'vitest'
import { validateLocalesAndUi } from '../web/validate-guide.ts'
import { checkUiMessages, scanUiSources, validateUi } from '../web/validate-ui.ts'
import { collect, guide } from './guide-fixture.ts'
import { data as planner } from './planner-snapshot.ts'

test('recursive UI validation rejects nested locale literals, including in i18n.ts', () => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-ui-'))
  onTestFinished(() => fs.rmSync(root, { recursive: true }))
  fs.mkdirSync(join(root, 'src', 'nested', 'deep'), { recursive: true })
  const literal = "{ 'zh-CN': 'a', en: 'b', ja: 'c' }"
  fs.writeFileSync(join(root, 'src/i18n.ts'), 'const LANGUAGE_LABELS = ' + literal + '\nconst other = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.tsx'), 'export const LANGUAGE_LABELS = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.test.ts'), 'const ignored = ' + literal)
  fs.writeFileSync(join(root, 'vite-new-plugin.ts'), 'export const copy = ' + literal)
  assert.deepEqual(validateUi(root, {}).sort(), [
    'inline locale copy at src/i18n.ts:2',
    'inline locale copy at src/nested/deep/new.tsx:1',
    'inline locale copy at vite-new-plugin.ts:1',
  ])
})

test('UI validation rejects unused message keys while allowing static, property, and dynamic references', () => {
  const web = fs.mkdtempSync(join(tmpdir(), 'guide-ui-web-'))
  const core = fs.mkdtempSync(join(tmpdir(), 'guide-ui-core-'))
  onTestFinished(() => {
    fs.rmSync(web, { recursive: true })
    fs.rmSync(core, { recursive: true })
  })
  fs.mkdirSync(join(web, 'src'), { recursive: true })
  fs.mkdirSync(join(core, 'src'), { recursive: true })
  fs.writeFileSync(
    join(web, 'src/view.tsx'),
    [
      'const kinds = { a: m.ui_prop_ref }',
      'const text = m.ui_called({}, { locale: "en" })',
      '// m.ui_commented_out()',
      'type DynamicKey = "ui_dynamic_web"',
    ].join('\n'),
  )
  fs.writeFileSync(join(core, 'src/skip.ts'), 'export const badge = () => "ui_dynamic_core"')
  const messages = {
    $schema: 'https://inlang.com/schema/inlang-message-format',
    ui_prop_ref: 'Prop',
    ui_called: 'Called',
    ui_dynamic_web: 'Dynamic web',
    ui_dynamic_core: 'Dynamic core',
    ui_commented_out: 'Commented',
    ui_unused_key: 'Unused',
  }
  assert.deepEqual(validateUi([web, core], messages).sort(), [
    'unused UI message ui_commented_out',
    'unused UI message ui_unused_key',
  ])
})

test('scanUiSources + checkUiMessages matches validateUi and validateLocalesAndUi uiScan option', () => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-ui-scan-'))
  onTestFinished(() => fs.rmSync(root, { recursive: true }))
  const web = join(root, 'packages/web')
  const core = join(root, 'packages/core')
  fs.mkdirSync(join(web, 'src'), { recursive: true })
  fs.mkdirSync(join(web, 'messages'), { recursive: true })
  fs.mkdirSync(join(core, 'src'), { recursive: true })
  fs.writeFileSync(
    join(web, 'src/view.tsx'),
    [
      'const kinds = { a: m.ui_prop_ref, b: m.ui_missing_prop }',
      'const text = m.called_missing({}, { locale: "en" })',
      "const inline = { 'zh-CN': 'a', en: 'b', ja: 'c' }",
    ].join('\n'),
  )
  fs.writeFileSync(join(core, 'src/skip.ts'), 'export const badge = () => "ui_dynamic_core"')

  const roots = [web, core]
  const scan = scanUiSources(roots)
  const catalog = {
    $schema: 'https://inlang.com/schema/inlang-message-format',
    ui_prop_ref: 'Prop',
    ui_unused: 'Unused',
  }
  for (const messages of [
    catalog,
    { ui_prop_ref: 'Prop', ui_missing_prop: 'Now present', called_missing: 'Present', ui_dynamic_core: 'Core' },
  ]) {
    assert.deepEqual(checkUiMessages(scan, messages).sort(), validateUi(roots, messages).sort())
  }

  for (const locale of ['zh-CN', 'en', 'ja']) {
    fs.writeFileSync(join(web, 'messages', locale + '.json'), JSON.stringify(catalog))
  }
  const direct = collect((check) => validateLocalesAndUi(guide, planner, root, check))
  const prescanned = collect((check) => validateLocalesAndUi(guide, planner, root, check, scan))
  assert.deepEqual(prescanned, direct)
  assert.ok(direct.some((message) => message.includes('unused UI message ui_unused')))
})
