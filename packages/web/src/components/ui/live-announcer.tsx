import { createContext, useCallback, useContext, useEffect, useRef, useState, type ReactNode } from 'react'

export type LivePoliteness = 'polite' | 'assertive'

export type AnnounceOptions = {
  politeness?: LivePoliteness
  debounceMs?: number
}

export type AnnounceFn = (message: string, options?: AnnounceOptions) => () => void

const noop = () => {}

const LiveAnnouncerContext = createContext<AnnounceFn>(() => noop)

const REPEAT_DELAY_MS = 30

export function LiveAnnouncer({ children }: { children?: ReactNode }) {
  const [politeMessage, setPoliteMessage] = useState('')
  const [assertiveMessage, setAssertiveMessage] = useState('')

  const lastMessageRef = useRef<Record<LivePoliteness, string>>({
    polite: '',
    assertive: '',
  })
  const pending = useRef<Record<LivePoliteness, () => void>>({ polite: noop, assertive: noop })

  const announce = useCallback<AnnounceFn>((message, options) => {
    const politeness = options?.politeness ?? 'polite'
    const setRegion = politeness === 'assertive' ? setAssertiveMessage : setPoliteMessage
    const text = message.trim()
    pending.current[politeness]()
    if (!text) return noop

    let timer: number
    const cancel = () => {
      if (pending.current[politeness] !== cancel) return
      window.clearTimeout(timer)
      pending.current[politeness] = noop
    }
    const publish = () => {
      pending.current[politeness] = noop
      lastMessageRef.current[politeness] = text
      setRegion(text)
    }
    const commit = () => {
      if (lastMessageRef.current[politeness] === text) {
        setRegion('')
        timer = window.setTimeout(publish, REPEAT_DELAY_MS)
      } else {
        publish()
      }
    }

    pending.current[politeness] = cancel
    const delay = politeness === 'polite' ? (options?.debounceMs ?? 0) : 0
    if (delay > 0) timer = window.setTimeout(commit, delay)
    else commit()
    return cancel
  }, [])

  useEffect(() => {
    const timers = pending.current
    return () => {
      timers.polite()
      timers.assertive()
    }
  }, [])

  return (
    <LiveAnnouncerContext value={announce}>
      {children}
      <div data-live-announcer="polite" role="status" aria-live="polite" aria-atomic="true" className="sr-only">
        {politeMessage}
      </div>
      <div data-live-announcer="assertive" role="alert" aria-live="assertive" aria-atomic="true" className="sr-only">
        {assertiveMessage}
      </div>
    </LiveAnnouncerContext>
  )
}

export function useAnnounce(): AnnounceFn {
  return useContext(LiveAnnouncerContext)
}
