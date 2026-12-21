import { useEffect, useState } from 'react'

// Stable loaders own promise caching. An undefined key pauses loading.
export function useAsyncResource<K, T>(load: (key: K) => Promise<T>, key: K | undefined) {
  const [attempt, setAttempt] = useState(0)
  const [result, setResult] = useState<{
    key: K
    load: typeof load
    value?: T
    failed: boolean
  }>()

  useEffect(() => {
    if (key === undefined) return
    let current = true
    load(key).then(
      (value) => {
        if (current) setResult({ key, load, value, failed: false })
      },
      () => {
        if (current) setResult({ key, load, failed: true })
      },
    )
    return () => {
      current = false
    }
  }, [key, load, attempt])

  const match = result && result.key === key && result.load === load ? result : undefined
  return {
    value: match?.value,
    failed: !!match?.failed,
    retry() {
      setResult(undefined)
      setAttempt((n) => n + 1)
    },
  }
}
