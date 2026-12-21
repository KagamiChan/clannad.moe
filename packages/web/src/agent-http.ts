export const CONTENT_SIGNAL = 'search=yes, ai-input=yes, ai-train=yes'
export const BLOCKED_CONTENT_SIGNAL = 'search=no, ai-input=no, ai-train=no'

const BLOCKED_AGENT_RE = /\b(?:ClaudeBot|Claude-Web|Claude-User|Claude-SearchBot|anthropic-ai|ClaudeCode|Claude-Code)\b/i

export function isBlockedAgent(userAgent: string | null): boolean {
  return Boolean(userAgent && BLOCKED_AGENT_RE.test(userAgent))
}

export function prefersMarkdown(acceptHeader: string | null): boolean {
  const qualities = new Map<string, number>()
  // A quoted media parameter can contain commas and semicolons.
  const ranges = acceptHeader?.replace(/"(?:[^"\\]|\\.)*"/g, '""').split(',') ?? []
  for (const range of ranges) {
    const type = range.split(';', 1)[0].trim().toLowerCase()
    if (type !== 'text/markdown' && type !== 'text/html' && type !== 'text/*' && type !== '*/*') continue
    const weight = /;\s*q\s*=([^;]*)/i.exec(range)?.[1].trim()
    const quality = weight && /^[+-]?(?:\d+\.?\d*|\.\d+)$/.test(weight)
      ? Math.max(0, Math.min(1, Number(weight))) : 1
    qualities.set(type, Math.max(qualities.get(type) ?? 0, quality))
  }
  const markdown = qualities.get('text/markdown') ?? 0
  const html = qualities.get('text/html') ?? qualities.get('text/*') ?? qualities.get('*/*') ?? 0
  return markdown > 0 && markdown >= html
}

export function estimateMarkdownTokens(markdown: string) {
  return Math.max(1, Math.ceil(new TextEncoder().encode(markdown).length / 4))
}

export function serializeJsonLd(data: object) {
  return JSON.stringify(data).replaceAll('<', '\\u003c')
}

export function discoveryHeaders({ href, rel, type }: { href: string; rel: string; type: string }) {
  return {
    Link: '<' + href + '>; rel="' + rel + '"; type="' + type + '"',
    'Content-Signal': CONTENT_SIGNAL,
  }
}
