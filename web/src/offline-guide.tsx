import { Alert, AlertDescription } from '@/components/ui/alert'
import { Card, CardFooter, CardHeader, CardTitle } from '@/components/ui/card'
import { Progress } from '@/components/ui/progress'
import { useEffect, useRef, useState } from 'react'
import { Download } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { LANG_KEY, m, type Lang } from './i18n'
import { activateOfflineUpdate, activeOfflineWorker, checkOfflineUpdate, contactOfflineWorker } from './offline-client'

type State = {
  savedAt: number | null
  status: 'loading' | 'available' | 'busy' | 'stale' | 'error' | 'unavailable'
  progress?: { completed: number; total: number }
}

export function OfflineGuide({ lang }: { lang: Lang }) {
  if (!import.meta.env.PROD) return null
  return <OfflineStatus key={lang} lang={lang} />
}

function OfflineStatus({ lang }: { lang: Lang }) {
  const [state, setState] = useState<State>({ status: 'loading', savedAt: null })
  const [activating, setActivating] = useState(false)
  const worker = useRef<ServiceWorker>(null)
  const disconnect = useRef<() => void>(() => {})
  const locale = { locale: lang }

  function request(target: ServiceWorker, type: 'status' | 'save' | 'clear', language: Lang) {
    disconnect.current()
    let cancelled = false
    const close = contactOfflineWorker(target, type, LANG_KEY[language], async response => {
      if (response.type === 'progress') {
        setState(old => ({ ...old, status: 'busy', progress: response }))
        return
      }
      const { savedAt } = response
      const failed = response.type === 'error'
      if (response.reason === 'stale') {
        setState({ status: navigator.onLine ? 'stale' : 'available', savedAt })
        return
      }
      if (type === 'save' && failed) {
        const update = navigator.onLine && await checkOfflineUpdate()
        if (!cancelled) setState({ status: update && navigator.onLine ? 'stale' : 'error', savedAt })
        return
      }
      setState({ status: failed ? 'error' : 'available', savedAt })
      if (type !== 'save' && navigator.onLine && !cancelled) {
        const update = await checkOfflineUpdate()
        if (update && navigator.onLine && !cancelled) setState({ status: 'stale', savedAt })
      }
    })
    disconnect.current = () => {
      cancelled = true
      close()
    }
  }

  useEffect(() => {
    let generation = 0
    const connect = async () => {
      const current = ++generation
      disconnect.current()
      worker.current = null
      setState({ status: 'loading', savedAt: null })
      try {
        const target = await activeOfflineWorker()
        if (current !== generation) return
        if (!target) {
          setState({ status: 'unavailable', savedAt: null })
          return
        }
        worker.current = target
        request(target, 'status', lang)
      } catch {
        if (current === generation) setState({ status: 'unavailable', savedAt: null })
      }
    }
    const offline = () => {
      setState(old => old.status === 'stale' ? { ...old, status: 'available' } : old)
    }
    void connect()
    window.addEventListener('offline', offline)
    window.addEventListener('online', connect)
    navigator.serviceWorker?.addEventListener('controllerchange', connect)
    return () => {
      generation++
      window.removeEventListener('offline', offline)
      window.removeEventListener('online', connect)
      disconnect.current()
      navigator.serviceWorker?.removeEventListener('controllerchange', connect)
    }
  }, [lang])

  function doAction(type: 'save' | 'clear') {
    const target = worker.current
    if (!target) return
    setState(old => ({ ...old, status: 'busy', progress: undefined }))
    try {
      request(target, type, lang)
    } catch {
      setState(old => ({ ...old, status: 'error' }))
    }
  }

  async function reload() {
    setActivating(true)
    if (!await activateOfflineUpdate()) setActivating(false)
  }

  const busy = activating || state.status === 'busy' || state.status === 'loading'
  const stale = state.status === 'stale'
  const copy = state.progress
    ? m.ui_offline_progress(state.progress, locale)
    : state.status === 'busy'
      ? m.ui_offline_working({}, locale)
      : state.status === 'error'
        ? m.ui_offline_error({}, locale)
        : state.status === 'unavailable'
          ? m.ui_offline_unavailable({}, locale)
          : state.savedAt
            ? m.ui_offline_saved({}, locale)
            : m.ui_offline_hint({}, locale)

  return (
    <Card className="offline-guide" data-offline-state={state.status} data-saved={Boolean(state.savedAt)}>
      <CardHeader className="gap-2">
        <CardTitle className="flex items-center gap-1.5">
          <Download size={15} aria-hidden="true" className="shrink-0 text-[var(--accent-sky)]" />
          {m.ui_offline_title({}, locale)}
        </CardTitle>
        <Alert role="status" variant={state.status === 'error' ? 'destructive' : busy || stale ? 'info' : state.savedAt ? 'success' : 'default'}>
          <AlertDescription>{stale ? m.ui_offline_stale({}, locale) : copy}</AlertDescription>
        </Alert>
        {state.progress && (
          <Progress aria-label={m.ui_offline_title({}, locale)} value={state.progress.completed} max={state.progress.total} />
        )}
      </CardHeader>
      {state.status !== 'unavailable' && (
        <CardFooter>
          <Button type="button" size="sm" variant="outline" disabled={busy} onClick={stale ? reload : () => doAction('save')}
            className="h-auto min-h-8 max-w-full whitespace-normal text-left">
            {stale ? m.ui_offline_reload({}, locale) : state.savedAt ? m.ui_offline_refresh({}, locale) : m.ui_offline_save({}, locale)}
          </Button>
          {state.savedAt && (
            <Button type="button" size="sm" variant="ghost" disabled={busy} onClick={() => doAction('clear')}
              className="h-auto min-h-8 max-w-full whitespace-normal text-left">
              {m.ui_offline_clear({}, locale)}
            </Button>
          )}
        </CardFooter>
      )}
    </Card>
  )
}
