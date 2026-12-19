export const CONTENT_SIGNAL = 'search=yes, ai-input=yes, ai-train=yes'

export function prefersMarkdown(acceptHeader: string | null): boolean {
  let markdown = 0
  let html = 0
  // A quoted media parameter can contain commas and semicolons.
  const ranges = acceptHeader?.replace(/"(?:[^"\\]|\\.)*"/g, '""').split(',') ?? []
  for (const range of ranges) {
    const type = range.split(';', 1)[0].trim().toLowerCase()
    if (type !== 'text/markdown' && type !== 'text/html') continue
    const weight = /;\s*q\s*=([^;]*)/i.exec(range)?.[1].trim()
    const quality = weight && /^[+-]?(?:\d+\.?\d*|\.\d+)$/.test(weight)
      ? Math.max(0, Math.min(1, Number(weight))) : 1
    if (type === 'text/markdown') markdown = Math.max(markdown, quality)
    else html = Math.max(html, quality)
  }
  return markdown > 0 && markdown >= html
}

export function estimateMarkdownTokens(markdown: string) {
  return Math.max(1, Math.ceil(new TextEncoder().encode(markdown).length / 4))
}

export function serializeJsonLd(data: object) {
  return JSON.stringify(data).replaceAll('<', '\\u003c')
}

export function alternateHeaders(url: string) {
  return {
    Link: '<' + url + '>; rel="alternate"; type="text/markdown"',
    'Content-Signal': CONTENT_SIGNAL,
  }
}
