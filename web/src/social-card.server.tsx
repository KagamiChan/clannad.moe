import { env } from 'cloudflare:workers'
import { initWasm, Resvg } from '@resvg/resvg-wasm'
import raster from '@resvg/resvg-wasm/index_bg.wasm'
import satori, { init } from 'satori/standalone'
import layout from 'satori/layout.wasm'
import cards, { brand } from 'virtual:social-cards'
import { LightOrbSvg } from './brand'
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

export async function socialCard(request: Request) {
  const url = new URL(request.url)
  const card = cards.get(url.pathname)
  if (!card) return new Response('Not found', { status: 404 })

  const { category, title, route, body } = card
  ready ??= Promise.all([init(layout), initWasm(raster)])
  const [light, semibold] = await Promise.all([font(brand, url), font(body, url), ready])
  const ems = Array.from(title).reduce((width, char) => width + (/[ -~]/.test(char) ? 0.54 : 1), 0)
  const size = Math.min(104, Math.floor(980 / ems))
  const svg = await satori(
    <div style={{
      width: '100%', height: '100%', display: 'flex', flexDirection: 'column',
      backgroundImage: 'linear-gradient(180deg, #e4f3ff 0%, #fbfcfa 50%, #fff2cf 100%)',
      color: '#1b2b3a', fontFamily: 'Plex', fontWeight: 600,
    }}>
      <div style={{ height: 9, backgroundImage: 'linear-gradient(90deg, #7eb8e8 0%, #9ecff4 28%, #f1ca69 56%, #f0b5c7 100%)' }} />
      <div style={{ display: 'flex', alignItems: 'center', margin: '64px 76px', fontWeight: 300, fontSize: 38, letterSpacing: 9 }}>
        <LightOrbSvg id="brand" size={94} />
        <span style={{ marginLeft: 18 }}>{site}</span>
      </div>
      <div style={{ display: 'flex', alignItems: 'center', margin: '40px 100px 24px', color: '#326b91', fontSize: 36 }}>
        {route && <RouteIcon routeId={route} size={48} stroke="#326b91" style={{ marginRight: 20 }} />}
        {category}
      </div>
      <div style={{ marginLeft: 100, fontSize: size, lineHeight: 1.15 }}>{title}</div>
    </div>,
    {
      width: 1200, height: 630,
      fonts: [
        { name: 'Plex', weight: 300, data: light },
        { name: 'Plex', weight: 600, data: semibold },
      ],
    },
  )
  const renderer = new Resvg(svg)
  try {
    const image = renderer.render()
    try {
      return new Response(image.asPng() as Uint8Array<ArrayBuffer>, {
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
