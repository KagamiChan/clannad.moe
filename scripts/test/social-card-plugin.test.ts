import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { test } from 'vitest'
import { socialCards, type SocialCardsOptions } from '../../packages/web/vite-social-plugin.ts'

const WOFF_SIG = 'wOFF'
const requireFromWeb = createRequire(new URL('../../packages/web/package.json', import.meta.url))

type SubsetFn = NonNullable<SocialCardsOptions['subset']>
interface SocialCardEntry {
  category: string
  title: string
  subtitle: string
  route?: string
  body: string
  caption?: string
}
interface SatoriModule {
  default: (
    element: unknown,
    options: { width: number; height: number; fonts: Array<{ name: string; weight: number; data: Buffer }> },
  ) => Promise<string>
}

function readFullWoffFont(family: string, weight: string) {
  const suffix = family ? '-' + family.toLowerCase() : ''
  const hinted = family ? 'hinted/' : ''
  const path = `../../packages/web/node_modules/@ibm/plex-sans${suffix}/fonts/complete/woff/${hinted}IBMPlexSans${family}-${weight}.woff`
  return readFileSync(new URL(path, import.meta.url))
}

test('socialCards plugin pre-subsets each font once to SFNT, deduplicates Stage 2, emits valid WOFF1 assets, and matches baseline Satori SVG output', async () => {
  const { default: realSubsetFont } = (await import(pathToFileURL(requireFromWeb.resolve('subset-font')).href)) as {
    default: SubsetFn
  }
  const satori = (requireFromWeb('satori') as SatoriModule).default

  const calls: Array<{ source: Buffer; text: string; targetFormat: string | undefined; result: Buffer }> = []
  const spySubset: SubsetFn = async (source, text, options) => {
    const result = await realSubsetFont(source, text, options)
    calls.push({ source, text, targetFormat: options?.targetFormat, result })
    return result
  }

  const plugin = socialCards({ subset: spySubset })
  const resolveId = plugin.resolveId as (id: string) => string | undefined
  const load = plugin.load as (id: string) => Promise<string> | undefined
  const generateBundle = plugin.generateBundle as (this: {
    environment: { name: string }
    emitFile: (file: { type: 'asset'; fileName: string; source: Buffer }) => void
  }) => Promise<void>

  const virtualId = resolveId('virtual:social-cards')
  assert.equal(virtualId, '\0virtual:social-cards')
  const code = await load(virtualId)
  assert.ok(code)

  // Non-client environments must not emit font assets.
  const ssrEmitted: string[] = []
  await generateBundle.call({ environment: { name: 'ssr' }, emitFile: (file) => ssrEmitted.push(file.fileName) })
  assert.deepEqual(ssrEmitted, [])

  const assets = new Map<string, Buffer>()
  await generateBundle.call({
    environment: { name: 'client' },
    emitFile(file) {
      assert.equal(file.type, 'asset')
      assets.set('/' + file.fileName, file.source)
    },
  })

  const mod = (await import('data:text/javascript;base64,' + Buffer.from(code).toString('base64'))) as {
    brand: string
    default: Map<string, SocialCardEntry>
  }
  const cards = mod.default
  assert.ok(cards.size > 0)
  const countsByLocale = ['zh', 'en', 'ja'].map((locale) => {
    const paths = [...cards.keys()].filter((p) => p.startsWith('/' + locale + '/og/'))
    assert.ok(paths.length > 0, 'missing social cards for ' + locale)
    assert.ok(cards.has(`/${locale}/og/home.png`), 'missing home card for ' + locale)
    assert.ok(cards.has(`/${locale}/og/guide/nagisa.png`), 'missing nagisa card for ' + locale)
    return paths.length
  })
  assert.equal(new Set(countsByLocale).size, 1, 'expected equal social card counts across zh, en, ja')

  const stage1Calls = calls.filter((c) => c.targetFormat === 'sfnt')
  const woffCalls = calls.filter((c) => c.targetFormat === 'woff')
  const brandCalls = woffCalls.filter((c) => c.source.toString('ascii', 0, 4) === WOFF_SIG)
  const stage2Calls = woffCalls.filter((c) => c.source.toString('ascii', 0, 4) !== WOFF_SIG)

  assert.equal(brandCalls.length, 1)
  assert.equal(brandCalls[0].text, 'CLANNAD.MOE')
  assert.equal(stage1Calls.length, 6)
  const stage1UnionBuffers = new Set<Buffer>()
  for (const call of stage1Calls) {
    assert.equal(call.source.toString('ascii', 0, 4), WOFF_SIG)
    assert.notEqual(call.result.toString('ascii', 0, 4), WOFF_SIG)
    assert.ok(call.result.length < call.source.length)
    stage1UnionBuffers.add(call.result)
  }

  const totalCardFontSlots = [...cards.values()].reduce((sum, card) => sum + 1 + (card.caption ? 1 : 0), 0)
  assert.ok(stage2Calls.length < totalCardFontSlots, 'expected Stage 2 to deduplicate shared character sets')
  const seenStage2Keys = new Set<string>()
  const bufferIds = new Map<Buffer, number>()
  let nextBufferId = 0
  for (const call of stage2Calls) {
    assert.ok(stage1UnionBuffers.has(call.source), 'Stage 2 must read from a Stage 1 SFNT union buffer')
    const id = bufferIds.get(call.source) ?? (bufferIds.set(call.source, nextBufferId), nextBufferId++)
    const dedupeKey = id + '\0' + call.text
    assert.ok(!seenStage2Keys.has(dedupeKey), 'duplicate Stage 2 subsetFont call for ' + call.text)
    seenStage2Keys.add(dedupeKey)
  }

  function assertValidWoffAsset(assetPath: string) {
    const bytes = assets.get(assetPath)
    assert.ok(bytes && bytes.length > 0, 'missing asset ' + assetPath)
    assert.equal(bytes.toString('ascii', 0, 4), WOFF_SIG, 'invalid WOFF1 signature for ' + assetPath)
    const expectedPath = '/og-fonts/' + createHash('sha256').update(bytes).digest('hex').slice(0, 16) + '.woff'
    assert.equal(assetPath, expectedPath)
    return bytes
  }

  const brandBytes = assertValidWoffAsset(mod.brand)
  for (const [cardPath, card] of cards) {
    assertValidWoffAsset(card.body)
    if (card.subtitle) {
      assert.ok(card.caption, 'expected caption font for ' + cardPath)
      assertValidWoffAsset(card.caption)
    } else {
      assert.equal(card.caption, undefined, 'expected undefined caption for empty subtitle on ' + cardPath)
    }
  }

  // Verify Satori SVG rendering matches direct one-stage WOFF1 subsetting for Latin (en) and CJK (zh, ja).
  for (const cardPath of ['/en/og/home.png', '/zh/og/guide/nagisa.png', '/ja/og/guide/nagisa.png']) {
    const card = cards.get(cardPath)
    assert.ok(card, 'missing sample card ' + cardPath)
    const prefix = cardPath.split('/')[1]
    const family = prefix === 'zh' ? 'SC' : prefix === 'ja' ? 'JP' : ''
    const twoStageBody = assertValidWoffAsset(card.body)
    const twoStageCaption = card.caption ? assertValidWoffAsset(card.caption) : undefined
    const baselineBody = await realSubsetFont(readFullWoffFont(family, 'SemiBold'), card.category + card.title, {
      targetFormat: 'woff',
    })
    const baselineCaption = card.subtitle
      ? await realSubsetFont(readFullWoffFont(family, 'Regular'), card.subtitle, { targetFormat: 'woff' })
      : undefined
    const element = {
      type: 'div',
      props: {
        style: {
          width: '100%',
          height: '100%',
          display: 'flex',
          flexDirection: 'column',
          fontFamily: 'Plex',
          fontWeight: 600,
        },
        children: [
          card.category ? { type: 'div', props: { style: { fontSize: 36 }, children: card.category } } : null,
          { type: 'div', props: { style: { fontSize: 64 }, children: card.title } },
          card.subtitle
            ? { type: 'div', props: { style: { fontWeight: 400, fontSize: 28 }, children: card.subtitle } }
            : null,
        ].filter(Boolean),
      },
    }
    const renderSvg = (bodyBuf: Buffer, captionBuf: Buffer | undefined) =>
      satori(element, {
        width: 1200,
        height: 630,
        fonts: [
          { name: 'Plex', weight: 300, data: brandBytes },
          ...(captionBuf ? [{ name: 'Plex', weight: 400, data: captionBuf }] : []),
          { name: 'Plex', weight: 600, data: bodyBuf },
        ],
      })
    assert.equal(
      await renderSvg(twoStageBody, twoStageCaption),
      await renderSvg(baselineBody, baselineCaption),
      'Satori SVG mismatch for ' + cardPath,
    )
  }
})
