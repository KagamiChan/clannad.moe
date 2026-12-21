import { Buffer } from 'node:buffer'
import { crc32, deflateSync, inflateSync } from 'node:zlib'
import { env } from 'cloudflare:workers'
import { initWasm, Resvg } from '@resvg/resvg-wasm'
import raster from '@resvg/resvg-wasm/index_bg.wasm'
import satori, { init } from 'satori/standalone'
import layout from 'satori/layout.wasm'
import cards, { brand } from 'virtual:social-cards'
import { DangoSvg } from './brand'
import { site } from './editorial'
import { RouteIcon } from './icons'

const fonts = new Map<string, ArrayBuffer>()
let ready: Promise<unknown> | undefined

async function font(path: string, url: URL) {
  const cached = fonts.get(path)
  if (cached) return cached
  const response = await env.ASSETS.fetch(new URL(path, url))
  if (!response.ok) throw new Error('Missing social font ' + path)
  const data = await response.arrayBuffer()
  fonts.set(path, data)
  return data
}

// Resvg emits a single IDAT between IHDR and IEND. Recompress only oversized
// cards, preserving the filtered scanlines and all original pixel values.
function compactPng(bytes: Uint8Array) {
  const png = Buffer.from(bytes)
  if (png.length < 60 * 1024) return png
  const start = png.indexOf('IDAT')
  const end = start + 4 + png.readUInt32BE(start - 4)
  if (png.toString('ascii', end + 8, end + 12) !== 'IEND') throw new Error('Unexpected resvg PNG layout')
  const data = deflateSync(inflateSync(png.subarray(start + 4, end)))
  const result = Buffer.concat([png.subarray(0, start + 4), data, png.subarray(end)])
  result.writeUInt32BE(data.length, start - 4)
  const checksum = start + 4 + data.length
  result.writeUInt32BE(crc32(result.subarray(start, checksum)), checksum)
  return result
}

export async function socialCard(request: Request) {
  const url = new URL(request.url)
  const card = cards.get(url.pathname)
  if (!card) return new Response('Not found', { status: 404 })

  const { category, title, subtitle, route, body, caption } = card
  ready ??= Promise.all([init(layout), initWasm(raster)])
  const [light, semibold, regular] = await Promise.all([
    font(brand, url),
    font(body, url),
    caption && font(caption, url),
    ready,
  ])
  const ems = Array.from(title).reduce((width, char) => width + (/[ -~]/.test(char) ? 0.54 : 1), 0)
  const size = Math.min(104, Math.floor(740 / ems))
  const svg = await satori(
    <div
      style={{
        width: '100%',
        height: '100%',
        display: 'flex',
        flexDirection: 'column',
        backgroundImage: 'linear-gradient(180deg, #e4f3ff 0%, #fbfcfa 50%, #fff2cf 100%)',
        color: '#1b2b3a',
        fontFamily: 'Plex',
        fontWeight: 600,
      }}
    >
      <div
        style={{
          height: 9,
          backgroundImage: 'linear-gradient(90deg, #7eb8e8 0%, #9ecff4 28%, #f1ca69 56%, #f0b5c7 100%)',
        }}
      />
      <div
        style={{
          display: 'flex',
          alignItems: 'center',
          margin: '64px 76px',
          fontWeight: 300,
          fontSize: 38,
          letterSpacing: 9,
        }}
      >
        <DangoSvg id="brand" size={50} />
        <span style={{ marginLeft: 18 }}>{site}</span>
      </div>
      {category && (
        <div
          style={{ display: 'flex', alignItems: 'center', margin: '12px 100px 20px', color: '#326b91', fontSize: 36 }}
        >
          {route && <RouteIcon routeId={route} size={48} stroke="#326b91" style={{ marginRight: 20 }} />}
          {category}
        </div>
      )}
      <div style={{ marginLeft: 100, marginTop: category ? 0 : 58, fontSize: size, lineHeight: 1.15 }}>{title}</div>
      {subtitle && (
        <div
          style={{
            marginLeft: 100,
            marginTop: 24,
            maxWidth: 680,
            fontWeight: 400,
            fontSize: 28,
            lineHeight: 1.5,
            color: '#4e657a',
          }}
        >
          {subtitle}
        </div>
      )}
      <div style={{ display: 'flex', position: 'absolute', right: 54, bottom: 38, width: 262, height: 196 }}>
        <div style={{ display: 'flex', position: 'absolute', left: 0, bottom: 0 }}>
          <DangoSvg id="sky" tone="sky" size={140} facing="right" />
        </div>
        <div style={{ display: 'flex', position: 'absolute', right: 0, bottom: 0 }}>
          <DangoSvg id="sakura" tone="sakura" size={140} facing="left" />
        </div>
        <div style={{ display: 'flex', position: 'absolute', left: 80, bottom: 76 }}>
          <DangoSvg id="cream" tone="cream" size={102} facing="left" />
        </div>
      </div>
    </div>,
    {
      width: 1200,
      height: 630,
      fonts: [
        { name: 'Plex', weight: 300, data: light },
        ...(regular ? [{ name: 'Plex', weight: 400 as const, data: regular }] : []),
        { name: 'Plex', weight: 600, data: semibold },
      ],
    },
  )
  const renderer = new Resvg(svg)
  try {
    const image = renderer.render()
    try {
      return new Response(compactPng(image.asPng()), {
        headers: {
          'Content-Type': 'image/png',
          'Cache-Control': 'public, max-age=86400, s-maxage=604800',
        },
      })
    } finally {
      image.free()
    }
  } finally {
    renderer.free()
  }
}
