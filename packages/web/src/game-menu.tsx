import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { CommentSegments, ReferenceToken } from './comment-body'
import { showChoiceDestination } from './node-schema'
import { cn } from '@/lib/utils'
import type { SteamMenu, SteamOutcome } from './data'
import { localeParens, localeSeparator, m, type Lang } from './i18n'
import { menuHasVisibleDetails } from './localize-guide'

export function VariantNote({ menu, lang }: { menu: SteamMenu; lang: Lang }) {
  return menu.variantNoteSegments ? (
    <span className="leading-[1.9] [&_.token-ref]:inline-block [&_.token-ref]:max-w-full [&_.token-ref]:leading-normal">
      <CommentSegments segments={menu.variantNoteSegments} lang={lang} />
    </span>
  ) : (
    menu.variantNote
  )
}

function outcomeKind(choice: { outcome?: SteamOutcome | null }) {
  return choice.outcome?.kind ?? ''
}

const tagBase = 'menu-tag ml-1.5 inline-block rounded-full px-1.5 align-middle text-[0.66rem] font-medium'

export function GameMenu({
  menus,
  lang,
  sectionId,
  targetSection,
  onNavigate,
  destination,
  mode = 'current',
}: {
  menus: SteamMenu[]
  lang: Lang
  sectionId: string
  targetSection: (id: string) => string | undefined
  onNavigate: (nodeId: string) => void
  destination: (id: string, exit: boolean) => string
  mode?: 'current' | 'referenced'
}) {
  const current =
    mode === 'current' ? menus.filter((menu) => menu.role === 'live-choice' && menuHasVisibleDetails(menu)) : []
  const historical =
    mode === 'current' ? menus.filter((menu) => menu.role !== 'live-choice' && menuHasVisibleDetails(menu)) : []
  if (!menus.length || (mode === 'current' && !current.length && !historical.length)) return null

  const sep = localeSeparator(lang)
  function renderMenu(menu: SteamMenu, kindOfMenu: 'current' | 'historical' | 'referenced', index = 0, inTab = false) {
    const count = kindOfMenu === 'current' ? current.length : kindOfMenu === 'historical' ? historical.length : 1
    const active = menu.variants?.find((variant) => variant.active)
    const otherVariants = menu.variants?.filter((variant) => !variant.active) ?? []
    const choices = [...menu.choices].sort((a, b) => a.index - b.index)
    return (
      <div className={cn('menu-block', kindOfMenu)} key={`${menu.scriptMenuId}:${index}`}>
        {count > 1 && !inTab && (
          <h4 className="menu-alternative mt-3 border-t pt-2 text-sm font-semibold">
            {m.ui_alternative({ n: index + 1, total: count }, { locale: lang })}
            {!active && menu.variantNote && (
              <>
                {sep}
                <VariantNote menu={menu} lang={lang} />
              </>
            )}
          </h4>
        )}
        {inTab && !active && menu.variantNote && (
          <p className="mt-2 mb-2 text-xs font-medium text-[var(--ink-secondary)]">
            <VariantNote menu={menu} lang={lang} />
          </p>
        )}
        {active && (
          <strong className="text-sm text-emerald-800">
            {active.partner}
            {sep}
            {m.ui_variant_active({}, { locale: lang })}
          </strong>
        )}
        {menu.prompt && (
          <p className="menu-prompt mb-3 border-l-2 border-[var(--accent-sky-border)] pl-3 text-sm leading-relaxed text-[var(--ink-primary)]">
            {menu.prompt}
          </p>
        )}
        {menu.note && (
          <p className="menu-note my-1.5 text-[0.86rem] whitespace-pre-line text-[var(--ink-secondary)]">
            {menu.noteSegments ? <CommentSegments segments={menu.noteSegments} lang={lang} /> : menu.note}
          </p>
        )}
        <ol className="menu-choices mt-1.5 mb-0 grid list-none gap-2 p-0">
          {choices.map((choice) => {
            const kind = outcomeKind(choice)
            const locale = { locale: lang }
            const tags = []
            if (choice.extra) tags.push([m.ui_choice_extra({}, locale), 'bg-[#eef3f8] text-[var(--ink-muted)]'])
            if (kind === 'exit') tags.push([m.ui_choice_exit({}, locale), 'exit bg-[#fcebf0] text-[#a53352]'])
            const retry = kind === 'retry' || kind === 'conditional-retry'
            if (retry)
              tags.push([
                (kind === 'retry' ? m.ui_choice_retry : m.ui_choice_conditional)({}, locale),
                'retry bg-[#eaf4fc] text-[#1f5c96]',
              ])
            const accessible = [choice.text, ...tags.map(([label]) => label), choice.outcome?.text]
              .filter(Boolean)
              .join(sep)
            const target =
              choice.nodeId && showChoiceDestination(kindOfMenu, sectionId, targetSection(choice.nodeId))
                ? choice.nodeId
                : undefined
            return (
              <li
                className={cn(
                  'menu-choice rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-2',
                  choice.extra && 'extra border-dashed',
                )}
                key={choice.index}
                aria-label={accessible}
              >
                <div className="menu-choice-text font-semibold leading-[1.45] text-[var(--ink-primary)]">
                  <b className="text-[0.78em] text-[var(--accent-gold)]" aria-hidden="true">
                    {choice.index + 1}.
                  </b>{' '}
                  <span>{choice.text}</span>
                  {tags.map(([label, tone]) => (
                    <span key={label} className={cn(tagBase, tone)}>
                      {label}
                    </span>
                  ))}
                </div>
                {choice.outcome && (
                  <small className="mt-0.5 block text-[0.72rem] text-muted-foreground">{choice.outcome.text}</small>
                )}
                {target && (
                  <span className="menu-actions mt-1.5 flex flex-wrap items-center gap-1.5">
                    <button type="button" className="text-left text-xs" onClick={() => onNavigate(target)}>
                      <ReferenceToken reference={{ nodeId: target }}>
                        {destination(target, kind === 'exit')}
                      </ReferenceToken>
                    </button>
                  </span>
                )}
              </li>
            )
          })}
        </ol>
        {!!otherVariants.length && (
          <details className="menu-variants mt-2.5 rounded-lg border border-dashed border-[var(--border-strong)] bg-[#f8fbfe] px-2.5 py-2 text-[0.82rem]">
            <summary className="cursor-pointer font-semibold text-[var(--accent-sky-deep)]">
              {m.ui_variants_title({}, { locale: lang })}
              {localeParens(lang, String(otherVariants.length))}
            </summary>
            <p className="my-1.5 text-muted-foreground">
              {menu.variantNote ? (
                <VariantNote menu={menu} lang={lang} />
              ) : (
                m.ui_variant_reference({}, { locale: lang })
              )}
            </p>
            <ul className="mt-1 mb-0 pl-4">
              {otherVariants.map((variant) => (
                <li key={variant.id}>
                  <strong>{variant.partner}</strong>
                  {variant.prompt && <blockquote className="my-1">{variant.prompt}</blockquote>}
                  <ol className="mt-[0.15rem] mb-[0.45rem] pl-[1.1rem]">
                    {[...variant.choices]
                      .sort((a, b) => a.index - b.index)
                      .map((choice) => (
                        <li className="text-[var(--ink-secondary)]" key={choice.serial ?? choice.index}>
                          {choice.nodeId ? (
                            <button type="button" className="text-left" onClick={() => onNavigate(choice.nodeId!)}>
                              <ReferenceToken reference={{ nodeId: choice.nodeId }}>{choice.text}</ReferenceToken>
                            </button>
                          ) : (
                            choice.text
                          )}
                        </li>
                      ))}
                  </ol>
                </li>
              ))}
            </ul>
          </details>
        )}
      </div>
    )
  }

  if (mode === 'referenced') {
    return (
      <section
        className="game-menu referenced rounded-xl border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-3 py-2.5"
        aria-label={m.ui_referenced_menu_title({}, { locale: lang })}
      >
        <h3 className="mb-1.5 flex flex-wrap items-baseline gap-1.5 text-[0.84rem] font-semibold tracking-[0.02em] text-[var(--accent-sky-deep)]">
          {m.ui_referenced_menu_title({}, { locale: lang })}
        </h3>
        {menus.map((menu, i) => renderMenu(menu, 'referenced', i))}
      </section>
    )
  }

  return (
    <>
      {current.length > 0 && (
        <section className="game-menu current" aria-label={m.ui_game_menu_title({}, { locale: lang })}>
          {current.length > 1 ? (
            <Tabs
              key={current.map((menu, i) => `${menu.scriptMenuId}:${i}`).join('|')}
              defaultValue={`${current[0].scriptMenuId}:0`}
              className="gap-2"
            >
              <TabsList className="flex-wrap">
                {current.map((menu, i) => (
                  <TabsTrigger
                    key={`${menu.scriptMenuId}:${i}`}
                    value={`${menu.scriptMenuId}:${i}`}
                    className="menu-alternative"
                  >
                    {m.ui_alternative({ n: i + 1, total: current.length }, { locale: lang })}
                  </TabsTrigger>
                ))}
              </TabsList>
              {current.map((menu, i) => (
                <TabsContent key={`${menu.scriptMenuId}:${i}`} value={`${menu.scriptMenuId}:${i}`}>
                  {renderMenu(menu, 'current', i, true)}
                </TabsContent>
              ))}
            </Tabs>
          ) : (
            renderMenu(current[0], 'current', 0)
          )}
        </section>
      )}
      {historical.length > 0 && (
        <details className="game-menu historical rounded-xl border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-3 py-2.5">
          <summary className="cursor-pointer text-[0.84rem] font-semibold text-[var(--accent-sky-deep)]">
            {m.ui_historical_menu_title({}, { locale: lang })}
          </summary>
          <div className="mt-2">{historical.map((menu, i) => renderMenu(menu, 'historical', i))}</div>
        </details>
      )}
    </>
  )
}
