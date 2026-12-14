import { m, type Lang } from '../i18n'
import { manifest } from '../manifest'

const miscLogos = import.meta.glob<string>('../assets/guidebook/Ori/Misc/Misc_Logo_*.png', {
  query: '?url',
  import: 'default',
  eager: true,
})

export function CreditLogos({ lang }: { lang: Lang }) {
  const locale = { locale: lang }
  const labels = {
    kami: m.ui_credits_logos_kami({}, locale),
    keyfc: m.ui_credits_logos_keyfc({}, locale),
    clannad: m.ui_credits_logos_clannad({}, locale),
  }

  return (
    <figure className="mt-10 rounded-xl border border-[var(--border-soft)] bg-white px-5 py-4 shadow-[var(--shadow-card)]">
      <div className="credit-logos flex flex-wrap items-center justify-center sm:justify-start gap-4">
        {manifest.assets?.creditLogos?.map(({ key, file }) => (
          <img
            key={key}
            className="h-7 w-auto opacity-95 transition-opacity hover:opacity-100"
            src={miscLogos['../assets/guidebook/Ori/' + file]}
            alt={labels[key as keyof typeof labels]}
          />
        ))}
      </div>
      <figcaption className="mt-3 text-xs text-[var(--ink-muted)]">
        {m.ui_credits_caption({}, locale)}
      </figcaption>
    </figure>
  )
}
