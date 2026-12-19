import type { ChapterContent, ChapterGroup, ChapterPart } from './chapter-types'

import type { Edge } from './types'

const labels = {
  'zh-CN': { warning: '剧透警告：本章全文包含未遮挡的剧透。', upstream: '前置路径' },
  en: { warning: 'Spoiler warning: This full chapter contains unmasked spoilers.', upstream: 'Previous paths' },
  ja: { warning: 'ネタバレ注意：この章の全文ではネタバレを隠していません。', upstream: '直前の分岐' },
}

export const chapterCredit = '2008 KamiKey/KeyFC guide · Lean 4 verification for Steam build 6751983'

function markdownText(text: string) {
  return text.replace(/\r?\n/g, '  \n').replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
    .replace(/[\\`*_[\]~|#]|!(?=\[)/g, '\\$&')
}

export function markdownLink(label: string, href: string) {
  return '[' + markdownText(label) + '](' + href + ')'
}

function renderParts(parts: ChapterPart[]) {
  return parts.map(({ text, href }) => href ? markdownLink(text, href.replace('/guide/', '/guide-markdown/')) : markdownText(text)).join('')
}

function renderGroup(group: ChapterGroup, indent = ''): string[] {
  const prefix = group.label ? [indent + '**' + markdownText(group.label) + '**', ''] : []
  if (group.note) prefix.push(indent + markdownText(group.note), '')
  const items = group.items.flatMap(({ parts, groups }, index) => [
    indent + (group.ordered ? (index + 1) + '. ' : '- ') + renderParts(parts).replaceAll('\n', '\n' + indent + (group.ordered ? '   ' : '  ')),
    ...(groups ?? []).flatMap(child => renderGroup(child, indent + (group.ordered ? '   ' : '  '))),
  ])
  return [...prefix, ...items]
}

export function renderChapterMarkdown(chapter: ChapterContent, edges: Edge[]) {
  const { warning, upstream } = labels[chapter.lang]
  const source = new URL(chapter.markdown, chapter.source).href
  const nodes = new Map(chapter.nodes.map(node => [node.id, node]))
  const parents = new Map<string, string[]>()
  const forks = new Set<string>()
  const seen = new Set<string>()
  for (const { from, to } of edges) {
    if (seen.has(from)) forks.add(from)
    seen.add(from)
    const incoming = parents.get(to) ?? []
    incoming.push(from)
    parents.set(to, incoming)
  }
  function context(id: string) {
    const incoming = parents.get(id)
    if (!incoming) return []
    const link = (key: string) => markdownLink(nodes.get(key)!.title, source + '#' + key)
    // Keep a short answer (such as Yes) paired with its question.
    return ['**' + upstream + '**', '', ...incoming.flatMap(parent => {
      const questions = parents.get(parent)?.filter(key => forks.has(key)) ?? []
      return questions.length ? questions.map(key => '- ' + link(key) + ' → ' + link(parent)) : ['- ' + link(parent)]
    }), '']
  }

  return [
    '# ' + markdownText(chapter.title),
    '',
    '> ' + warning,
    '',
    '> ' + chapterCredit,
    '',
    '- Locale: `' + chapter.lang + '`',
    '- sectionId: `' + chapter.sectionId + '`',
    '- Route: ' + markdownText(chapter.route),
    '- Canonical source: `' + chapter.source + '`',
    '',
    ...chapter.nodes.flatMap(node => [
      '## ' + markdownText(node.title) + ' <a id="' + node.id + '"></a>',
      '',
      '`' + node.id + '` · ' + markdownText(node.kind) + ' · ' + markdownLink('Markdown', source + '#' + node.id),
      '',
      ...context(node.id),
      ...node.notes.flatMap(parts => [renderParts(parts), '']),
      ...node.groups.flatMap(group => [...renderGroup(group), '']),
    ]),
  ].join('\n')
}
