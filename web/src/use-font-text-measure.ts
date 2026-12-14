import { useEffect, useMemo, useState } from 'react'
import type { Lang } from './i18n'
import type { TextMeasure } from './layout'

export function useFontTextMeasure(lang: Lang) {
  const [measureEpoch, setMeasureEpoch] = useState(0)

  // The first render (server and hydration) uses deterministic fallback
  // metrics so the markup is identical in both environments. After mounting,
  // canvas metrics and self-hosted IBM Plex webfonts refine the layout in place
  // as unicode-range subsets finish loading.
  const measureText = useMemo<TextMeasure | undefined>(() => {
    if (!measureEpoch || typeof document === 'undefined') return undefined
    const canvas = document.createElement('canvas')
    const context = canvas.getContext('2d')
    if (!context) return undefined
    const fontFamily =
      lang === 'ja'
        ? "'IBM Plex Sans', 'IBM Plex Sans JP', 'IBM Plex Sans SC', system-ui, sans-serif"
        : "'IBM Plex Sans', 'IBM Plex Sans SC', 'IBM Plex Sans JP', system-ui, sans-serif"
    const cache = new Map<string, number>()
    return (text, fontPx, weight) => {
      const key = weight + '|' + fontPx + '|' + text
      const cached = cache.get(key)
      if (cached !== undefined) return cached
      context.font = `${weight} ${fontPx}px ${fontFamily}`
      const width = context.measureText(text).width
      cache.set(key, width)
      return width
    }
  }, [measureEpoch, lang])

  useEffect(() => {
    let active = true
    let frame = 0
    const bump = () => {
      if (!active) return
      cancelAnimationFrame(frame)
      frame = requestAnimationFrame(() => {
        if (active) setMeasureEpoch((value) => value + 1)
      })
    }

    setMeasureEpoch((value) => value + 1)
    if (typeof document === 'undefined' || !document.fonts) {
      return () => {
        active = false
        cancelAnimationFrame(frame)
      }
    }

    void document.fonts.ready.then(bump)
    document.fonts.addEventListener?.('loadingdone', bump)
    return () => {
      active = false
      cancelAnimationFrame(frame)
      document.fonts.removeEventListener?.('loadingdone', bump)
    }
  }, [lang])

  return measureText
}
