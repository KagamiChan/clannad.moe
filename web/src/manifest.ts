import manifestData from '../../data/manifest.json'
import { LANG_KEY, routeLabel, sectionTitle, type Lang, type LangKey } from './i18n'
import type { Manifest } from './types'

export const manifest = manifestData as Manifest

const routesBySection = new Map(
  manifest.routes.flatMap(route => route.sections.map(({ sectionId }) => [sectionId, route] as const)),
)

export function routeOfSection(sectionId: string) {
  return routesBySection.get(sectionId)
}

export function sectionExists(sectionId: string): boolean {
  return routesBySection.has(sectionId)
}

export function jumpTargetTitle(sectionId: string, lang: Lang) {
  const route = routeOfSection(sectionId)
  if (!route) return sectionId
  return route.sections.length === 1 ? routeLabel(lang, route.id) : sectionTitle(lang, sectionId)
}

export type SectionLinkTarget =
  | { to: '/$lang/guide/$route'; params: { lang: LangKey; route: string } }
  | { to: '/$lang/guide/$route/$page'; params: { lang: LangKey; route: string; page: string } }

export function sectionLink(sectionId: string, lang: Lang): SectionLinkTarget {
  const [route, page] = sectionId.split('/')
  return page
    ? { to: '/$lang/guide/$route/$page', params: { lang: LANG_KEY[lang], route, page } }
    : { to: '/$lang/guide/$route', params: { lang: LANG_KEY[lang], route } }
}

export function resolveGuideUrl(
  routeId: string,
  page?: string,
): { sectionId: string; redirect: boolean } | null {
  const sectionId = page ? routeId + '/' + page : routeEntry(routeId)
  if (!sectionId || !sectionExists(sectionId)) return null
  return { sectionId, redirect: !page && routeId !== sectionId }
}

export function routeEntry(routeId: string): string | undefined {
  return manifest.routes.find((route) => route.id === routeId)?.sections[0]?.sectionId
}
