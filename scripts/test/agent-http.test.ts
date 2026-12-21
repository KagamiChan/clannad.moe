import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  estimateMarkdownTokens,
  isBlockedAgent,
  prefersMarkdown,
  serializeJsonLd,
} from '../../packages/web/src/agent-http.ts'

test('only an explicit positive Markdown preference wins, including ties', () => {
  for (const accept of [
    null,
    '',
    '*/*',
    'text/*',
    'application/json',
    'text/markdownx',
    'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
    'text/markdown;q=0,*/*',
    'text/markdown;q=-1',
    'text/markdown;q=0.000,text/html;q=0',
    'text/markdown;q=.5,text/html',
    'text/html;q=.9,text/markdown;q=.7,text/html;q=.2',
    'text/html;q=oops,text/markdown;q=.999',
    'text/plain;note="x,text/markdown,y"',
  ])
    assert.equal(prefersMarkdown(accept), false, String(accept))
  for (const accept of [
    'text/markdown',
    'text/html,text/markdown',
    'text/markdown;q=0.001',
    ' TEXT/MARKDOWN ; charset=utf-8; Q = 0.5 , text/html;q=.500 ',
    'text/markdown;q=1.000,text/html;q=2',
    'text/markdown;q=,text/html',
    'text/markdown;q=0bad,text/html',
    'text/markdown;q=NaN',
    'text/markdown;q=0.1,text/markdown;q=.9,text/html;q=.8',
    'text/markdown;note="x;q=0,y";q=.8,text/html;q=.7',
  ])
    assert.equal(prefersMarkdown(accept), true, accept)
})

test('HTML uses the highest quality at the most specific matching range', () => {
  for (const accept of [
    'text/markdown;q=0.5, text/*;q=0.9',
    'text/markdown;q=0.5, */*;q=0.8',
    'text/markdown;q=0.001,*/*',
    'text/*;q=.9, text/markdown;q=.5, text/*;q=.2, */*;q=0',
    '*/*;q=.8, */*;q=.4, text/markdown;q=.5',
  ])
    assert.equal(prefersMarkdown(accept), false, accept)
  for (const accept of [
    'text/markdown, */*;q=0.8',
    'text/markdown;q=0.9, text/html;q=0.5, */*;q=1',
    'text/markdown;q=.5, text/*;q=.5, */*;q=1',
    'text/markdown;q=.1, text/html;q=0, text/*, */*',
    'text/markdown;q=.1, text/*;q=0, */*',
  ])
    assert.equal(prefersMarkdown(accept), true, accept)
})

test('token estimates round UTF-8 bytes up in groups of four', () => {
  for (const [text, expected] of [
    ['', 1],
    ['abcd', 1],
    ['abcde', 2],
    ['中文', 2],
    ['日🌸本', 3],
  ] as const) {
    assert.equal(estimateMarkdownTokens(text), expected)
  }
})

test('JSON-LD round trips without exposing HTML script delimiters', () => {
  const data = { name: '</script><script>alert("x")</script><!--' }
  const json = serializeJsonLd(data)
  assert.ok(!json.includes('<'))
  assert.deepEqual(JSON.parse(json), data)
})

test('blocked agent matcher targets Anthropic and Claude user agents only', () => {
  for (const ua of [
    'Mozilla/5.0 AppleWebKit/537.36 (KHTML, like Gecko; compatible; ClaudeBot/1.0; +claudebot@anthropic.com)',
    'Claude-Web/1.0',
    'Mozilla/5.0 (compatible; Claude-User/1.0; +Claude-User@anthropic.com)',
    'Claude-SearchBot/1.0',
    'anthropic-ai',
    'Claude-Code/1.0',
    'claudecode/2.0',
  ])
    assert.equal(isBlockedAgent(ua), true, ua)
  for (const ua of [
    null,
    '',
    'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7)',
    'Googlebot/2.1 (+http://www.google.com/bot.html)',
    'GPTBot/1.0',
    'curl/8.7.1',
    'ClaudetteBrowser/1.0',
  ])
    assert.equal(isBlockedAgent(ua), false, String(ua))
})
