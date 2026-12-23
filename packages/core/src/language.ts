export type Lang = 'zh-CN' | 'en' | 'ja'
export type LangKey = 'zh' | 'en' | 'ja'

export function isLang(value: string | null | undefined): value is Lang {
  return value === 'zh-CN' || value === 'en' || value === 'ja'
}

export const DEFAULT_LANG: Lang = 'zh-CN'
export const LANGUAGE_COOKIE = 'clannad:lang'

export const LANGS: Lang[] = ['zh-CN', 'en', 'ja']
export const LANG_KEY = Object.fromEntries(LANGS.map((lang) => [lang, lang.split('-')[0]])) as Record<Lang, LangKey>

export function languageFromPrefix(prefix: string): Lang | undefined {
  return LANGS.find((lang) => LANG_KEY[lang] === prefix)
}

export function languageFromPath(pathname: string): Lang | undefined {
  return languageFromPrefix(pathname.split('/')[1])
}

export function localeSeparator(lang: Lang | LangKey): string {
  return lang === 'ja' ? '・' : ' · '
}

export function localeSlash(lang: Lang | LangKey): string {
  return lang === 'ja' ? '／' : ' / '
}

export function localeParenPair(lang: Lang | LangKey, spaced = false): readonly [open: string, close: string] {
  return lang === 'en' ? [spaced ? ' (' : '(', ')'] : ['（', '）']
}

export function localeParens(lang: Lang | LangKey, text: string): string {
  const [open, close] = localeParenPair(lang, true)
  return open + text + close
}

export function localeSentenceJoin(
  lang: Lang | LangKey,
  parts: readonly (string | null | undefined | false)[],
): string {
  return parts.filter((part): part is string => Boolean(part)).join(lang === 'en' ? ' ' : '')
}

export function preferredLanguage(cookie?: string | null, acceptLanguage?: string | null): Lang {
  const stored = cookie
    ?.split(';')
    .map((part) => part.trim())
    .find((part) => part.startsWith(LANGUAGE_COOKIE + '='))
    ?.slice(LANGUAGE_COOKIE.length + 1)
    .trim()
  if (stored) {
    try {
      const lang = decodeURIComponent(stored)
      if (isLang(lang)) return lang
    } catch {
      // Ignore a malformed preference cookie.
    }
  }

  const preferences = (acceptLanguage ?? '').split(',').map((part) => {
    const [tag, weight = 'q=1'] = part.trim().split(';')
    const [language] = tag.toLowerCase().split('-')
    const quality = Number(weight.trim().match(/^q=(\d(?:\.\d*)?)$/i)?.[1])
    return { lang: languageFromPrefix(language), quality }
  })
  const best = preferences
    .filter(({ lang, quality }) => lang && quality > 0 && quality <= 1)
    .sort((a, b) => b.quality - a.quality)[0]
  return best?.lang ?? DEFAULT_LANG
}
