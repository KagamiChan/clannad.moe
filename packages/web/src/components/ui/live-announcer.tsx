import { createContext, useCallback, useContext, useEffect, useRef, useState, type ReactNode } from 'react'

export type LivePoliteness = 'polite' | 'assertive'

export type AnnounceOptions = {
  politeness?: LivePoliteness
  debounceMs?: number
}

export type AnnounceFn = (message: string, options?: AnnounceOptions) => void

const noopAnnounce: AnnounceFn = () => {}

const LiveAnnouncerContext = createContext<AnnounceFn>(noopAnnounce)

const REPEAT_DELAY_MS = 30

export function LiveAnnouncer({ children }: { children?: ReactNode }) {
  const [politeMessage, setPoliteMessage] = useState('')
  const [assertiveMessage, setAssertiveMessage] = useState('')

  const lastMessageRef = useRef<Record<LivePoliteness, string>>({
    polite: '',
    assertive: '',
  })
  const debounceTimerRef = useRef<Record<LivePoliteness, number | undefined>>({
    polite: undefined,
    assertive: undefined,
  })
  const repeatTimerRef = useRef<Record<LivePoliteness, number | undefined>>({
    polite: undefined,
    assertive: undefined,
  })

  const clearTimers = useCallback((politeness: LivePoliteness) => {
    if (debounceTimerRef.current[politeness] !== undefined) {
      window.clearTimeout(debounceTimerRef.current[politeness])
      debounceTimerRef.current[politeness] = undefined
    }
    if (repeatTimerRef.current[politeness] !== undefined) {
      window.clearTimeout(repeatTimerRef.current[politeness])
      repeatTimerRef.current[politeness] = undefined
    }
  }, [])

  const setRegion = useCallback((politeness: LivePoliteness, value: string) => {
    if (politeness === 'assertive') setAssertiveMessage(value)
    else setPoliteMessage(value)
  }, [])

  const commit = useCallback(
    (politeness: LivePoliteness, text: string) => {
      if (lastMessageRef.current[politeness] === text) {
        setRegion(politeness, '')
        repeatTimerRef.current[politeness] = window.setTimeout(() => {
          repeatTimerRef.current[politeness] = undefined
          lastMessageRef.current[politeness] = text
          setRegion(politeness, text)
        }, REPEAT_DELAY_MS)
        return
      }
      lastMessageRef.current[politeness] = text
      setRegion(politeness, text)
    },
    [setRegion],
  )

  const announce = useCallback<AnnounceFn>(
    (message, options) => {
      const politeness: LivePoliteness = options?.politeness ?? 'polite'
      const text = message.trim()
      clearTimers(politeness)
      if (!text) return
      const debounceMs = politeness === 'polite' ? (options?.debounceMs ?? 0) : 0
      if (debounceMs > 0) {
        debounceTimerRef.current[politeness] = window.setTimeout(() => {
          debounceTimerRef.current[politeness] = undefined
          commit(politeness, text)
        }, debounceMs)
        return
      }
      commit(politeness, text)
    },
    [clearTimers, commit],
  )

  useEffect(() => {
    return () => {
      clearTimers('polite')
      clearTimers('assertive')
    }
  }, [clearTimers])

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
