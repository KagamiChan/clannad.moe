import { useHydrated, useLocation, useNavigate } from '@tanstack/react-router'
import { useState } from 'react'
import { NativeSelect } from './components/ui/native-select'
import { isLang, LANG_KEY, LANGUAGE_LABELS, LANGS, m, type Lang } from './i18n'
import { LANGUAGE_COOKIE } from '@clannad/core/language'

export function LocaleSwitcher({ lang }: { lang: Lang }) {
  const navigate = useNavigate()
  const href = useLocation({ select: (location) => location.href })
  const hydrated = useHydrated()
  const [pending, setPending] = useState<Lang | null>(null)

  async function changeLanguage(next: string) {
    if (!isLang(next) || next === lang || pending) return
    setPending(next)
    document.cookie = LANGUAGE_COOKIE + '=' + next + '; path=/; max-age=31536000; SameSite=Lax'
    try {
      await navigate({
        href: href.replace(/^\/[^/?#]+/, '/' + LANG_KEY[next]),
        resetScroll: false,
      })
    } finally {
      setPending(null)
    }
  }

  return (
    <div className="lang flex shrink-0 items-center">
      <NativeSelect
        tone="mast"
        className="[&_option]:bg-white [&_option]:text-[var(--ink-primary)]"
        aria-label={m.ui_language({}, { locale: lang })}
        value={pending ?? lang}
        disabled={!hydrated || pending !== null}
        onChange={(event) => void changeLanguage(event.target.value)}
      >
        {LANGS.map((value) => (
          <option value={value} key={value} lang={value}>
            {LANGUAGE_LABELS[value]}
          </option>
        ))}
      </NativeSelect>
    </div>
  )
}
