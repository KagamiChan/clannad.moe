import { Serwist } from '@serwist/window'
import type { LangKey } from './language'

function registerWorker() {
  const client = new Serwist('/sw.js', { updateViaCache: 'none' })
  const registration = client.register({ immediate: true }).catch(error => {
    offline = undefined
    throw error
  })
  return { client, registration }
}

let offline: ReturnType<typeof registerWorker> | undefined

function offlineClient() {
  if (!import.meta.env.PROD || !('serviceWorker' in navigator)) return
  return offline ??= registerWorker()
}

export async function activeOfflineWorker(): Promise<ServiceWorker | undefined> {
  const service = offlineClient()
  if (!service) return
  const registered = await service.registration
  if (!registered) return
  if (navigator.serviceWorker.controller) return navigator.serviceWorker.controller
  if (registered.active) return registered.active
  const installing = registered.installing ?? registered.waiting
  if (!installing) throw new Error('The offline worker did not install')
  return new Promise((resolve, reject) => {
    const check = () => {
      if (installing.state === 'activated' || installing.state === 'redundant') {
        installing.removeEventListener('statechange', check)
        if (installing.state === 'activated') resolve(installing)
        else {
          offline = undefined
          reject(new Error('The offline worker did not activate'))
        }
      }
    }
    installing.addEventListener('statechange', check)
    check()
  })
}

export function watchOfflineUpdates(waiting: () => void, controlling: () => void) {
  const service = offlineClient()
  if (!service) return
  const { client } = service
  client.addEventListener('waiting', waiting)
  client.addEventListener('controlling', controlling)
  return () => {
    client.removeEventListener('waiting', waiting)
    client.removeEventListener('controlling', controlling)
  }
}

const updateTimeout = 5_000

export async function checkOfflineUpdate() {
  const service = offline
  if (!service || !navigator.onLine) return
  const registered = await service.registration.catch(() => undefined)
  if (!registered || !navigator.onLine) return
  if (!registered.waiting && !registered.installing) {
    let timer: ReturnType<typeof setTimeout>
    await Promise.race([
      service.client.update().catch(() => {}),
      new Promise<void>(resolve => { timer = setTimeout(resolve, updateTimeout) }),
    ]).finally(() => clearTimeout(timer))
  }
  if (navigator.onLine) return registered.waiting
}

export async function activateOfflineUpdate(): Promise<boolean> {
  const service = offline
  if (!service || !navigator.onLine) return false
  const registered = await service.registration.catch(() => undefined)
  if (!navigator.onLine) return false
  if (!registered?.waiting) {
    location.reload()
    return true
  }
  const { client } = service
  const activated = await new Promise<boolean>(resolve => {
    const finish = (success: boolean) => {
      clearTimeout(timer)
      client.removeEventListener('controlling', changed)
      window.removeEventListener('offline', cancel)
      resolve(success)
    }
    const changed = () => finish(true)
    const cancel = () => finish(false)
    const timer = setTimeout(cancel, updateTimeout)
    client.addEventListener('controlling', changed)
    window.addEventListener('offline', cancel)
    try {
      client.messageSkipWaiting()
    } catch {
      cancel()
    }
  })
  if (!activated || !navigator.onLine) return false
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
