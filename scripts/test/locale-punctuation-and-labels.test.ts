import type { Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { parseSelectTemplate, qualifyCommentLinks, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { chapterTitles, sourceKind } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, guide, sections } from './guide-fixture.ts'

test('source labels distinguish endings, live choices and events', () => {
  assert.equal(sourceKind({ kind: 'quit' }, true), 'ui_source_ending')
  assert.equal(sourceKind({ kind: 'selection' }, true), 'ui_condition_source')
  assert.equal(sourceKind({ kind: 'event' }, false), 'ui_source_event')
})

test('route entries qualify dates and chapter transitions distinguish destinations', () => {
  const bareDate = /^(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { sectionId, nodes } of sections) {
      const destinations = new Map<string, string>()
      for (const node of nodes) {
        if (node.dateRole !== 'entry') continue
        const title = index[node.id].text
        if (!sectionId.startsWith('public/')) assert.doesNotMatch(title, bareDate, lang + ' ' + node.id)
        destinations.set(title, sectionId)
      }
      for (const { kind, target } of nodes.flatMap((node) => node.jumps)) {
        if (kind !== 'transition') continue
        const label = index[target.nodeId].text
        const previous = destinations.get(label)
        if (previous) assert.equal(previous, target.sectionId, lang + ' ' + sectionId + ' · ' + label)
        destinations.set(label, target.sectionId)
      }
    }
  }
})

test('reading links qualify ambiguous labels unless adjacent text names the section', () => {
  const refs = ['a', 'b', 'c'].map((sectionId) => ({
    kind: 'node' as const,
    sectionId,
    nodeId: sectionId + '_0010',
  }))
  const segments = parseSelectTemplate('April 20: {0}, {1}, {2} on April 22.', refs, () => 'Stay')
  const titles = new Map([
    ['a', 'April 20'],
    ['b', 'April 21'],
    ['c', 'April 22'],
  ])
  const reading = qualifyCommentLinks(segments, (id) => titles.get(id)!)
  assert.equal(selectSegmentText(reading), 'April 20: Stay, April 21 · Stay, Stay on April 22.')
  assert.equal(selectSegmentText(segments), 'April 20: Stay, Stay, Stay on April 22.')
  const sameSection = parseSelectTemplate('{0} or {0}', refs, () => 'Stay')
  assert.deepEqual(
    qualifyCommentLinks(sameSection, (id) => titles.get(id)!),
    sameSection,
  )
})

test('short dates qualify only the matching day of an ambiguous pair', () => {
  const refs = [23, 24].map((day) => ({
    kind: 'node' as const,
    sectionId: 'public/apr-' + day,
    nodeId: 'day' + day,
  }))
  for (const date of ['24日', '24日の', '4/24', 'Apr 24', 'April 24', '24th']) {
    const segments = parseSelectTemplate('{0} or ' + date + ' {1}', refs, () => 'X')
    const parts = qualifyCommentLinks(segments, (id) => '4月' + id.slice(-2) + '日')
    assert.deepEqual(
      parts.filter((p) => p.kind === 'ref').map((p) => p.text),
      ['4月23日 · X', 'X'],
    )
  }
})

test('chapterTitles skips condition branches, falls back on duplicate safeTag, and propagates parent qualifiers', () => {
  const baseNode = (id: string, kind: Section['nodes'][number]['kind'], text: string) => ({
    id,
    kind,
    text,
    routeBadges: [],
    jumps: [],
  })
  const section: Section = {
    sectionId: 'test',
    title: 'Test',
    subtitle: '',
    route: 'Test',
    subgraphs: [],
    liveMenuIds: ['m1', 'm2'],
    nodes: [
      baseNode('cond1', 'condition', 'Check A'),
      baseNode('cond2', 'condition', 'Check B'),
      baseNode('yes1', 'selection', 'Yes'),
      baseNode('yes2', 'selection', 'Yes'),
      baseNode('m1', 'selection', 'Botan menu'),
      baseNode('m2', 'selection', 'Botan menu'),
      baseNode('c1', 'option', 'Throw Botan'),
      baseNode('c2', 'option', 'Throw Botan'),
      baseNode('after1', 'condition', 'Tomoyo branch'),
      baseNode('after2', 'condition', 'Fuko branch'),
      baseNode('d1', 'date', 'April 28'),
      baseNode('d2', 'date', 'April 29'),
      { ...baseNode('e1', 'quit', 'Bad Ending'), endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 1' } },
      { ...baseNode('e2', 'quit', 'Bad Ending'), endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 2' } },
    ],
    edges: [
      ['1', 'cond1', 'yes1'],
      ['2', 'cond2', 'yes2'],
      ['3', 'm1', 'c1'],
      ['4', 'm2', 'c2'],
      ['5', 'c1', 'after1'],
      ['6', 'c2', 'after2'],
      ['7', 'd1', 'e1'],
      ['8', 'd2', 'e2'],
    ].map(([id, from, to]) => ({ id, from, to, source: 'guidebook' })),
  }
  const table = {
    nodes: {},
    menus: [
      {
        scriptMenuId: 's1',
        parentId: 'm1',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c1' }],
      },
      {
        scriptMenuId: 's2',
        parentId: 'm2',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c2' }],
      },
    ],
  }
  const { qualify } = chapterTitles(section, table, (date) => `Next branch on ${date}`)
  assert.equal(qualify('yes1', 'Yes'), 'Yes')
  assert.equal(qualify('yes2', 'Yes'), 'Yes')
  assert.equal(qualify('m1', 'Botan menu'), 'Botan menu · Tomoyo branch')
  assert.equal(qualify('m2', 'Botan menu'), 'Botan menu · Fuko branch')
  assert.equal(qualify('c1', 'Throw Botan'), 'Throw Botan · Botan menu · Tomoyo branch')
  assert.equal(qualify('c2', 'Throw Botan'), 'Throw Botan · Botan menu · Fuko branch')
  assert.equal(qualify('e1', 'Bad Ending'), 'Bad Ending · Next branch on April 28')
  assert.equal(qualify('e2', 'Bad Ending'), 'Bad Ending · Next branch on April 29')
})

test('chapter Markdown pairs answers with forks and keeps variants and retries nested', () => {
  const chapter: ChapterContent = {
    lang: 'en',
    title: 'Example [April 20]',
    route: 'Common Route',
    sectionId: 'example',
    nodes: [
      {
        id: 'example_0010',
        title: 'Decide',
        kind: 'Choice',
        cardKind: 'selection',
        semanticKind: 'choice-menu',
        isOption: false,
        notes: [{ id: 'example', text: 'Returns only when the condition is met.' }],
        groups: [
          {
            label: 'Game choices',
            ordered: true,
            items: [
              {
                parts: [
                  { text: 'Take a chance' },
                  { text: ' — Conditional retry', target: { sectionId: 'example', nodeId: 'example_0010' } },
                ],
              },
              { parts: [{ text: 'Leave' }] },
            ],
          },
          {
            label: 'Other teammate variants',
            items: [
              {
                parts: [{ text: 'Teammate A' }],
                groups: [{ label: '', ordered: true, items: [{ parts: [{ text: 'Pass to A & B' }] }] }],
              },
            ],
          },
        ],
      },
    ],
  }
  const answer: Omit<ChapterContent['nodes'][number], 'id' | 'title'> = {
    kind: 'Answer',
    cardKind: 'option',
    semanticKind: 'choice-option',
    isOption: true,
    notes: [],
    groups: [],
  }
  chapter.nodes.push(
    {
      ...answer,
      id: 'yes',
      title: 'Yes',
      returnsToMenu: true,
      returnsToMenuLabel: 'Return [to] *menu*',
      safeTag: 'Safe',
    },
    { ...answer, id: 'no', title: 'No' },
    {
      id: 'next',
      title: 'Next',
      kind: 'Event',
      cardKind: 'event',
      semanticKind: 'event',
      isOption: false,
      notes: [],
      groups: [],
    },
  )
  const markdown = renderChapterMarkdown(chapter, [
    { id: 'a', from: 'example_0010', to: 'yes', source: 'test' },
    { id: 'b', from: 'example_0010', to: 'no', source: 'test' },
    { id: 'c', from: 'yes', to: 'next', source: 'test' },
  ])
  const labels = guide.catalogs.en.markdown
  const [header, ...cards] = markdown.split('\n## ')
  assert.deepEqual(header.trim().split('\n\n').slice(1), [
    '> ' + labels.warning,
    '> ' + labels.credit,
    '> ' + labels.llmPolicyNotice,
    [
      '- ' + labels.locale + ': `en`',
      '- ' + labels.sectionId + ': `example`',
      '- ' + labels.route + ': Common Route',
      '- ' + labels.canonicalSource + ': `https://clannad.moe/en/guide/example`',
    ].join('\n'),
  ])
  assert.doesNotMatch(cards.join('\n'), /\]\([^)]*\/guide\//)
  const next = markdown.split('<a id="next"></a>')[1]
  const url = 'https://clannad.moe/en/guide-markdown/example#'
  assert.ok(markdown.includes(`\`yes\` · Answer · Return \\[to\\] \\*menu\\* · Safe · [Markdown](${url}yes)`))
  assert.ok(markdown.includes(`\`no\` · Answer · [Markdown](${url}no)`))
  assert.ok(next.includes(`[Decide](${url}example_0010) → [Yes](${url}yes)`))
  assert.ok(!next.includes(url + 'no)'))
  assert.ok(markdown.startsWith('# Example \\[April 20\\]\n'))
  assert.ok(
    markdown.includes(
      '1. Take a chance[ — Conditional retry](https://clannad.moe/en/guide-markdown/example#example_0010)\n2. Leave\n',
    ),
  )
  assert.ok(markdown.includes('- Teammate A\n  1. Pass to A &amp; B\n'))
})
