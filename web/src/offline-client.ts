import type { LangKey } from './language'

let registration: Promise<ServiceWorkerRegistration> | undefined

export async function activeOfflineWorker(): Promise<ServiceWorker | undefined> {
  if (!import.meta.env.PROD || !('serviceWorker' in navigator)) return
  const workers = navigator.serviceWorker
  if (workers.controller) return workers.controller
  registration ??= workers.register('/sw.js', { updateViaCache: 'none' }).catch(error => {
    registration = undefined
    throw error
  })
  const registered = await registration
  if (registered.active) return registered.active
  const installing = registered.installing ?? registered.waiting
  if (!installing) throw new Error('The offline worker did not install')
  return new Promise((resolve, reject) => {
    const check = () => {
      if (installing.state === 'activated' || installing.state === 'redundant') {
        installing.removeEventListener('statechange', check)
        if (installing.state === 'activated') resolve(installing)
        else {
          registration = undefined
          reject(new Error('The offline worker did not activate'))
        }
      }
    }
    installing.addEventListener('statechange', check)
    check()
  })
}

async function offlineRegistration() {
  return registration ?? navigator.serviceWorker.getRegistration()
}

const updateTimeout = 5_000

export async function checkOfflineUpdate() {
  if (!navigator.onLine) return
  const registered = await offlineRegistration().catch(() => undefined)
  if (!registered || !navigator.onLine) return
  if (!registered.waiting && !registered.installing) {
    let timer: ReturnType<typeof setTimeout>
    await Promise.race([
      registered.update().catch(() => {}),
      new Promise<void>(resolve => { timer = setTimeout(resolve, updateTimeout) }),
    ]).finally(() => clearTimeout(timer))
  }
  if (navigator.onLine) return registered.waiting ?? registered.installing
}

export async function activateOfflineUpdate(): Promise<boolean> {
  if (!navigator.onLine) return false
  const registered = await offlineRegistration().catch(() => undefined)
  if (!navigator.onLine) return false
  const waiting = registered?.waiting
  if (waiting) {
    const activated = await new Promise<boolean>(resolve => {
      const finish = (success: boolean) => {
        clearTimeout(timer)
        navigator.serviceWorker.removeEventListener('controllerchange', changed)
        window.removeEventListener('offline', cancel)
        resolve(success)
      }
      const changed = () => finish(true)
      const cancel = () => finish(false)
      const timer = setTimeout(cancel, updateTimeout)
      navigator.serviceWorker.addEventListener('controllerchange', changed)
      window.addEventListener('offline', cancel)
      try {
        waiting.postMessage({ type: 'activate' })
      } catch {
        cancel()
      }
    })
    if (!activated || !navigator.onLine) return false
  }
  location.reload()
  return true
}

type Status = { type: 'status' | 'error'; savedAt: number | null; reason?: 'stale' }
type Progress = { type: 'progress'; completed: number; total: number }

export function contactOfflineWorker(
  worker: ServiceWorker,
  type: 'status' | 'save' | 'clear',
  lang: LangKey,
  onMessage: (response: Status | Progress) => void,
) {
  const channel = new MessageChannel()
  let timer: ReturnType<typeof setTimeout>
  const disconnect = () => {
    clearTimeout(timer)
    channel.port1.close()
  }
  const renew = () => {
    clearTimeout(timer)
    timer = setTimeout(() => {
      disconnect()
      onMessage({ type: 'error', savedAt: null })
    }, 30_000)
  }
  channel.port1.onmessage = (event: MessageEvent<(Status | Progress) & { lang?: LangKey }>) => {
    // A previous build may still control this page. Its dedicated port is locale-specific.
    if (event.data.lang && event.data.lang !== lang) return
    if (event.data.type === 'progress') renew()
    else disconnect()
    onMessage(event.data)
  }
  worker.postMessage({ type, lang }, [channel.port2])
  renew()
  return disconnect
}
