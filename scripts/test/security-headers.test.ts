import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'vitest'
import { BLOCKED_CONTENT_SIGNAL, CONTENT_SIGNAL } from '../../packages/web/src/agent-http.ts'
import { isHtmlContentType, withSecurityHeaders } from '../../packages/web/src/security-headers.ts'

const EXPECTED_REFERRER_POLICY = 'strict-origin-when-cross-origin'
const EXPECTED_PERMISSIONS_POLICY = 'camera=(), microphone=(), geolocation=()'
const EXPECTED_HTML_CSP =
  "default-src 'self'; base-uri 'self'; object-src 'none'; frame-ancestors 'none'; form-action 'self'; img-src 'self' data:; font-src 'self'; style-src 'self' 'unsafe-inline'; script-src 'self' 'unsafe-inline'; worker-src 'self'"

test('isHtmlContentType matches text/html media types only', () => {
  for (const value of ['text/html', 'text/html; charset=utf-8', ' TEXT/HTML ; charset=UTF-8 ']) {
    assert.equal(isHtmlContentType(value), true, value)
  }
  for (const value of [
    null,
    '',
    'text/plain; charset=utf-8',
    'text/markdown; charset=utf-8',
    'application/javascript',
  ]) {
    assert.equal(isHtmlContentType(value), false, String(value))
  }
})

test('withSecurityHeaders adds HTML and common security headers to SSR HTML while preserving existing headers', async () => {
  const original = new Response('<!doctype html><html><body>Hello</body></html>', {
    status: 200,
    headers: {
      'Content-Type': 'text/html; charset=utf-8',
      'Cache-Control': 'public, max-age=0',
      Vary: 'Accept',
      Link: '<https://clannad.moe/zh/guide-markdown/public/apr-14>; rel="alternate"; type="text/markdown"',
      'Content-Signal': CONTENT_SIGNAL,
    },
  })

  const secured = withSecurityHeaders(original)
  assert.equal(secured.status, 200)
  assert.equal(await secured.text(), '<!doctype html><html><body>Hello</body></html>')

  assert.equal(secured.headers.get('X-Content-Type-Options'), 'nosniff')
  assert.equal(secured.headers.get('Referrer-Policy'), EXPECTED_REFERRER_POLICY)
  assert.equal(secured.headers.get('Permissions-Policy'), EXPECTED_PERMISSIONS_POLICY)
  assert.equal(secured.headers.get('X-Frame-Options'), 'DENY')
  assert.equal(secured.headers.get('Content-Security-Policy'), EXPECTED_HTML_CSP)

  assert.equal(secured.headers.get('Content-Type'), 'text/html; charset=utf-8')
  assert.equal(secured.headers.get('Cache-Control'), 'public, max-age=0')
  assert.equal(secured.headers.get('Vary'), 'Accept')
  assert.equal(
    secured.headers.get('Link'),
    '<https://clannad.moe/zh/guide-markdown/public/apr-14>; rel="alternate"; type="text/markdown"',
  )
  assert.equal(secured.headers.get('Content-Signal'), CONTENT_SIGNAL)
})

test('withSecurityHeaders adds common headers without HTML-only headers to Markdown responses', async () => {
  const original = new Response('# April 14\n', {
    status: 200,
    headers: {
      'Content-Type': 'text/markdown; charset=utf-8',
      Link: '<https://clannad.moe/zh/guide/public/apr-14>; rel="canonical"',
      'Content-Signal': CONTENT_SIGNAL,
      'X-Markdown-Tokens': '42',
    },
  })

  const secured = withSecurityHeaders(original)
  assert.equal(secured.status, 200)
  assert.equal(await secured.text(), '# April 14\n')

  assert.equal(secured.headers.get('X-Content-Type-Options'), 'nosniff')
  assert.equal(secured.headers.get('Referrer-Policy'), EXPECTED_REFERRER_POLICY)
  assert.equal(secured.headers.get('Permissions-Policy'), EXPECTED_PERMISSIONS_POLICY)
  assert.equal(secured.headers.get('X-Frame-Options'), null)
  assert.equal(secured.headers.get('Content-Security-Policy'), null)

  assert.equal(secured.headers.get('Content-Type'), 'text/markdown; charset=utf-8')
  assert.equal(secured.headers.get('Link'), '<https://clannad.moe/zh/guide/public/apr-14>; rel="canonical"')
  assert.equal(secured.headers.get('Content-Signal'), CONTENT_SIGNAL)
  assert.equal(secured.headers.get('X-Markdown-Tokens'), '42')
})

test('withSecurityHeaders handles static assets including immutable responses and static HTML', async () => {
  const immutableRedirect = Response.redirect('https://clannad.moe/zh/', 307)
  assert.throws(() => immutableRedirect.headers.set('X-Test', '1'), TypeError)

  const securedRedirect = withSecurityHeaders(immutableRedirect)
  assert.equal(securedRedirect.status, 307)
  assert.equal(securedRedirect.headers.get('Location'), 'https://clannad.moe/zh/')
  assert.equal(securedRedirect.headers.get('X-Content-Type-Options'), 'nosniff')
  assert.equal(securedRedirect.headers.get('Referrer-Policy'), EXPECTED_REFERRER_POLICY)
  assert.equal(securedRedirect.headers.get('Permissions-Policy'), EXPECTED_PERMISSIONS_POLICY)

  const staticJs = new Response('console.log(1)', {
    status: 200,
    headers: {
      'Content-Type': 'text/javascript; charset=utf-8',
      'Cache-Control': 'public, max-age=31536000, immutable',
    },
  })
  const securedJs = withSecurityHeaders(staticJs)
  assert.equal(securedJs.headers.get('Cache-Control'), 'public, max-age=31536000, immutable')
  assert.equal(securedJs.headers.get('X-Content-Type-Options'), 'nosniff')
  assert.equal(securedJs.headers.get('Content-Security-Policy'), null)

  const offlineHtml = new Response('<!doctype html><title>Offline</title>', {
    status: 200,
    headers: {
      'Content-Type': 'text/html; charset=utf-8',
      'X-Frame-Options': 'DENY',
    },
  })
  const securedOffline = withSecurityHeaders(offlineHtml)
  assert.equal(securedOffline.headers.get('X-Frame-Options'), 'DENY')
  assert.equal(securedOffline.headers.get('Content-Security-Policy'), EXPECTED_HTML_CSP)
  assert.equal(securedOffline.headers.get('X-Content-Type-Options'), 'nosniff')
})

test('withSecurityHeaders preserves blocked-agent 403 headers while adding baseline headers', async () => {
  const blocked = new Response('Forbidden', {
    status: 403,
    headers: {
      'Content-Type': 'text/plain; charset=utf-8',
      'Content-Signal': BLOCKED_CONTENT_SIGNAL,
      'X-Robots-Tag': 'noindex, noai, noimageai',
    },
  })

  const secured = withSecurityHeaders(blocked)
  assert.equal(secured.status, 403)
  assert.equal(await secured.text(), 'Forbidden')
  assert.equal(secured.headers.get('Content-Type'), 'text/plain; charset=utf-8')
  assert.equal(secured.headers.get('Content-Signal'), BLOCKED_CONTENT_SIGNAL)
  assert.equal(secured.headers.get('X-Robots-Tag'), 'noindex, noai, noimageai')
  assert.equal(secured.headers.get('X-Content-Type-Options'), 'nosniff')
  assert.equal(secured.headers.get('Referrer-Policy'), EXPECTED_REFERRER_POLICY)
  assert.equal(secured.headers.get('Permissions-Policy'), EXPECTED_PERMISSIONS_POLICY)
  assert.equal(secured.headers.get('Content-Security-Policy'), null)
})

test('HTML CSP enforces required directives on secured HTML responses', () => {
  const secured = withSecurityHeaders(
    new Response('<!doctype html><html><body>Hello</body></html>', {
      status: 200,
      headers: { 'Content-Type': 'text/html; charset=utf-8' },
    }),
  )
  const csp = secured.headers.get('Content-Security-Policy') ?? ''
  const directives = new Set(
    csp
      .split(';')
      .map((part) => part.trim())
      .filter(Boolean),
  )
  for (const directive of [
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
  ]) {
    assert.ok(directives.has(directive), 'Missing CSP directive: ' + directive)
  }
})

test('static _headers defines matching global baseline security headers', () => {
  const headersFile = readFileSync('packages/web/public/_headers', 'utf8')
  const globalBlock = headersFile.split('\n\n')[0] ?? ''
  assert.ok(globalBlock.startsWith('/*\n'))
  assert.ok(globalBlock.includes('X-Content-Type-Options: nosniff'))
  assert.ok(globalBlock.includes('Referrer-Policy: ' + EXPECTED_REFERRER_POLICY))
  assert.ok(globalBlock.includes('X-Frame-Options: DENY'))
  assert.ok(globalBlock.includes('Permissions-Policy: ' + EXPECTED_PERMISSIONS_POLICY))
})
