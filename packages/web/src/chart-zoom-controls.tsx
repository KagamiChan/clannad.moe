import { memo } from 'react'
import { NativeSelect } from '@/components/ui/native-select'
import { useAnnounce } from '@/components/ui/live-announcer'
import { CalendarDays, MapIcon, Maximize2, Minus, Plus } from 'lucide-react'
import { localeSeparator, m, type Lang } from './i18n'

const ZOOM_STOPS = [0.25, 0.5, 0.75, 1, 1.25, 1.5, 2]

const zoomBtnClass =
  'inline-flex items-center justify-center gap-1 rounded-lg border-0 bg-transparent px-2 py-[0.34rem] text-[var(--ink-secondary)] transition-colors hover:bg-[var(--accent-sky-soft)] hover:text-[var(--accent-sky-deep)] guide-mobile:min-h-9 guide-mobile:min-w-9 max-[420px]:px-1.5 max-[420px]:py-1'

export const ChartZoomControls = memo(function ChartZoomControls({
  lang,
  zoom,
  changeZoom,
  onFit,
  fitMode,
  dates,
  onDate,
  showMap,
  setShowMap,
}: {
  lang: Lang
  zoom: number
  changeZoom: (next: number) => void
  onFit: () => void
  fitMode: 'full' | 'width'
  dates: { id: string; label: string }[]
  onDate: (id: string) => void
  showMap: boolean
  setShowMap: (show: boolean) => void
}) {
  const dateLabel = m.ui_date_jump({}, { locale: lang })
  const announce = useAnnounce()
  const applyZoom = (next: number) => {
    changeZoom(next)
    announce(m.ui_zoom_status({ percent: Math.round(next * 100) }, { locale: lang }))
  }
  return (
    <div className="zoom absolute bottom-4 left-4 z-[2] flex items-center gap-0.5 rounded-xl border border-[var(--border-soft)] bg-white/92 px-1.5 py-1 text-[0.8rem] shadow-[var(--shadow-float)] backdrop-blur-md guide-compact:static guide-compact:m-2.5 guide-compact:shrink-0 guide-compact:self-start max-[420px]:px-1 max-[420px]:py-0.5 max-[420px]:text-[0.74rem]">
      <button
        type="button"
        className={zoomBtnClass}
        aria-label={m.ui_zoom_out({}, { locale: lang })}
        onClick={() => {
          const prev = [...ZOOM_STOPS].reverse().find((s) => s < zoom - 0.01)
          applyZoom(prev ?? ZOOM_STOPS[0])
        }}
      >
        <Minus size={14} strokeWidth={2.2} aria-hidden="true" />
      </button>
      <button
        type="button"
        className={'zoom-reset tabular-nums ' + zoomBtnClass}
        aria-label={Math.round(zoom * 100) + '%' + localeSeparator(lang) + m.ui_zoom_reset({}, { locale: lang })}
        title={m.ui_zoom_reset({}, { locale: lang })}
        onClick={() => applyZoom(1)}
      >
        {Math.round(zoom * 100)}%
      </button>
      <button
        type="button"
        className={zoomBtnClass}
        aria-label={m.ui_zoom_in({}, { locale: lang })}
        onClick={() => {
          const next = ZOOM_STOPS.find((s) => s > zoom + 0.01)
          applyZoom(next ?? ZOOM_STOPS[ZOOM_STOPS.length - 1])
        }}
      >
        <Plus size={14} strokeWidth={2.2} aria-hidden="true" />
      </button>
      <button
        type="button"
        className={zoomBtnClass + ' min-[641px]:hidden'}
        aria-pressed={showMap}
        aria-label={m.ui_minimap_label({}, { locale: lang })}
        onClick={() => setShowMap(!showMap)}
      >
        <MapIcon size={14} aria-hidden="true" />
      </button>
      <span className="mx-0.5 h-4 w-px bg-[var(--border-soft)]" aria-hidden="true" />
      <button type="button" className={'zoom-fit ' + zoomBtnClass} onClick={onFit}>
        <Maximize2 className="max-[360px]:hidden" size={13} strokeWidth={2} aria-hidden="true" />
        <span className="whitespace-nowrap">
          {(fitMode === 'width' ? m.ui_fit_width : m.ui_fit)({}, { locale: lang })}
        </span>
      </button>
      {dates.length > 1 && (
        <span className="relative inline-flex">
          <CalendarDays
            size={15}
            aria-hidden
            className="pointer-events-none absolute top-1/2 left-2 z-10 -translate-y-1/2"
          />
          <NativeSelect
            aria-label={dateLabel}
            title={dateLabel}
            value=""
            onChange={(event) => onDate(event.target.value)}
            className="h-9 w-36 cursor-pointer border-0 bg-transparent pl-7 shadow-none max-[540px]:w-10 max-[540px]:px-0 max-[540px]:text-transparent"
          >
            <option value="" disabled>
              {dateLabel}
            </option>
            {dates.map(({ id, label }) => (
              <option className="text-foreground" key={id} value={id}>
                {label}
              </option>
            ))}
          </NativeSelect>
        </span>
      )}
    </div>
  )
})
