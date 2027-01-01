import { canonicalUrl, chapterPath, markdownPath } from './public-pages.ts'
import { catalogFor } from './catalog.ts'
import type { ChapterContent, ChapterGroup, ChapterPart } from './chapter-types'

import type { Edge } from '@clannad/core/types'

export const llmPolicyNotice =
  'Project content license: CC BY-NC-SA 4.0. Separate access policy: clannad.moe blocks automated crawling and retrieval by Anthropic, PBC, Claude models, and Claude Code. The repository blocks their use of workspace tools.'

function markdownText(text: string) {
  return text
    .replace(/\r?\n/g, '  \n')
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replace(/[\\`*_[\]~|#]|!(?=\[)/g, '\\$&')
}

export function markdownLink(label: string, href: string) {
  return '[' + markdownText(label) + '](' + href + ')'
}

function renderParts(parts: ChapterPart[], lang: ChapterContent['lang']) {
  return parts
    .map(({ text, target }) =>
      target
        ? markdownLink(
            text,
            canonicalUrl(lang, markdownPath(target.sectionId)) +
              (target.nodeId ? '#' + encodeURIComponent(target.nodeId) : ''),
          )
        : markdownText(text),
    )
    .join('')
}

function renderGroup(group: ChapterGroup, lang: ChapterContent['lang'], indent = ''): string[] {
  const prefix = group.label
    ? [
        indent +
          (group.kind === 'commentNote'
            ? '### ' + markdownText(group.label)
            : '**' + (group.labelParts ? renderParts(group.labelParts, lang) : markdownText(group.label)) + '**'),
        '',
      ]
    : []
  if (group.noteParts?.length || group.note) {
    prefix.push(indent + (group.noteParts ? renderParts(group.noteParts, lang) : markdownText(group.note!)), '')
  }
  if (group.annotation)
    prefix.push(
      indent +
        '*' +
        (group.annotationParts ? renderParts(group.annotationParts, lang) : markdownText(group.annotation)) +
        '*',
      '',
    )
  if (group.itemsLabel) prefix.push(indent + '**' + markdownText(group.itemsLabel) + '**', '')
  const items = group.items.flatMap(({ parts, groups }, index) => [
    indent +
      (group.ordered ? index + 1 + '. ' : '- ') +
      renderParts(parts, lang).replaceAll('\n', '\n' + indent + (group.ordered ? '   ' : '  ')),
    ...(groups ?? []).flatMap((child) => renderGroup(child, lang, indent + (group.ordered ? '   ' : '  '))),
  ])
  const lines = items.length ? [...prefix, ...items] : prefix.slice(0, -1)
  if (group.tier !== 'emphasis') return lines
  return lines.flatMap((line) =>
    line.split('\n').map((subline) => (subline ? indent + '> ' + subline.slice(indent.length) : indent + '>')),
  )
}

export function renderChapterMarkdown(chapter: ChapterContent, edges: Edge[]) {
  const {
    warning,
    upstream,
    credit,
    llmPolicyNotice: policyNotice,
    locale,
    sectionId,
    route,
    canonicalSource,
  } = catalogFor(chapter.lang).markdown
  const source = canonicalUrl(chapter.lang, markdownPath(chapter.sectionId))
  const nodes = new Map(chapter.nodes.map((node) => [node.id, node]))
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
    return [
      '**' + upstream + '**',
      '',
      ...incoming.flatMap((parent) => {
        // At a join, a direct path can bypass the fork. Keep it alongside the menu.
        const paths = parents.get(parent) ?? []
        return paths.some((key) => forks.has(key))
          ? paths
              .filter((key) => forks.has(key) || !nodes.get(key)?.isOption)
              .map((key) => '- ' + link(key) + ' → ' + link(parent))
          : ['- ' + link(parent)]
      }),
      '',
    ]
  }

  return [
    '# ' + markdownText(chapter.title),
    '',
    '> ' + warning,
    '',
    '> ' + credit,
    '',
    '> ' + policyNotice,
    '',
    '- ' + locale + ': `' + chapter.lang + '`',
    '- ' + sectionId + ': `' + chapter.sectionId + '`',
    '- ' + route + ': ' + markdownText(chapter.route),
    '- ' + canonicalSource + ': `' + canonicalUrl(chapter.lang, chapterPath(chapter.sectionId)) + '`',
    '',
    ...chapter.nodes.flatMap((node) => [
      '## ' + markdownText(node.title) + ' <a id="' + node.id + '"></a>',
      '',
      '`' +
        node.id +
        '` · ' +
        markdownText(node.kind) +
        (node.returnsToMenuLabel ? ' · ' + markdownText(node.returnsToMenuLabel) : '') +
        (node.safeTag ? ' · ' + markdownText(node.safeTag) : '') +
        ' · ' +
        markdownLink('Markdown', source + '#' + node.id),
      '',
      ...(node.parentLink
        ? [
            '**' + markdownText(node.parentLink.label) + '**',
            '',
            '- ' + renderParts(node.parentLink.parts, chapter.lang),
            '',
          ]
        : context(node.id)),
      ...node.notes.flatMap((note) => [
        ...(!note.parts || note.parts.length > 0
          ? [note.parts ? renderParts(note.parts, chapter.lang) : markdownText(note.text), '']
          : []),
        ...(note.bullets?.length
          ? [...note.bullets.map((item) => '- ' + renderParts(item.parts, chapter.lang).replaceAll('\n', '\n  ')), '']
          : []),
      ]),
      ...node.groups.flatMap((group) => [...renderGroup(group, chapter.lang), '']),
    ]),
  ].join('\n')
}
