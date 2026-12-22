export const REFERRER_POLICY = 'strict-origin-when-cross-origin'
export const PERMISSIONS_POLICY = 'camera=(), microphone=(), geolocation=()'

export const HTML_CONTENT_SECURITY_POLICY = [
  "default-src 'self'",
  "base-uri 'self'",
  "object-src 'none'",
  "frame-ancestors 'none'",
  "form-action 'self'",
  "img-src 'self' data:",
  "font-src 'self'",
  "style-src 'self' 'unsafe-inline'",
  "script-src 'self' 'unsafe-inline'",
  "worker-src 'self'",
].join('; ')

export const COMMON_SECURITY_HEADERS: readonly (readonly [string, string])[] = [
  ['X-Content-Type-Options', 'nosniff'],
  ['Referrer-Policy', REFERRER_POLICY],
  ['Permissions-Policy', PERMISSIONS_POLICY],
]

export const HTML_SECURITY_HEADERS: readonly (readonly [string, string])[] = [
  ['X-Frame-Options', 'DENY'],
  ['Content-Security-Policy', HTML_CONTENT_SECURITY_POLICY],
]

const HTML_CONTENT_TYPE_RE = /^\s*text\/html\s*(?:;|$)/i

export function isHtmlContentType(contentType: string | null): boolean {
  return Boolean(contentType && HTML_CONTENT_TYPE_RE.test(contentType))
}

export function withSecurityHeaders(response: Response): Response {
  if (response.status === 101) return response

  const headers = new Headers(response.headers)
  for (const [name, value] of COMMON_SECURITY_HEADERS) {
    if (!headers.has(name)) headers.set(name, value)
  }
  if (isHtmlContentType(headers.get('content-type'))) {
    for (const [name, value] of HTML_SECURITY_HEADERS) {
      if (!headers.has(name)) headers.set(name, value)
    }
  }

  return new Response(response.body, {
    status: response.status,
    statusText: response.statusText,
    headers,
  })
}
