import * as Dialog from '@radix-ui/react-dialog'
import * as React from 'react'
import { ChevronLeft, ChevronRight, LocateFixed, Pin, X } from 'lucide-react'
import { cn, isImeKey } from '@/lib/utils'
import { Button } from './button'

interface SideSheetProps extends React.HTMLAttributes<HTMLDivElement> {
  ref?: React.Ref<HTMLDivElement>
  bodyRef?: React.Ref<HTMLDivElement>
  historyNav?: {
    backLabel: string
    forwardLabel: string
    onBack?: () => void
    onForward?: () => void
  }
  bookmarkAction?: { label: string; pressed: boolean; onToggle: () => void }
  locateAction?: { label: string; onLocate: () => void }
  fallbackFocus?: string
  flush?: boolean
  /** When false, children manage their own flex layout and scroll region (e.g. via SideSheetBody). */
  scrollable?: boolean
  label: string
  closeLabel: string
  onClose: () => void
}

interface SideSheetBodyProps extends React.HTMLAttributes<HTMLDivElement> {
  ref?: React.Ref<HTMLDivElement>
  flush?: boolean
}

const SideSheetBodyRefContext = React.createContext<React.Ref<HTMLDivElement> | undefined>(undefined)

function assignRef<T>(ref: React.Ref<T> | undefined, value: T | null) {
  if (typeof ref === 'function') ref(value)
  else if (ref) ref.current = value
}

export function SideSheetBody({ ref, flush, className, ...props }: SideSheetBodyProps) {
  const sheetBodyRef = React.useContext(SideSheetBodyRefContext)
  const setBodyRef = React.useCallback(
    (node: HTMLDivElement | null) => {
      assignRef(ref, node)
      if (sheetBodyRef && sheetBodyRef !== ref) assignRef(sheetBodyRef, node)
    },
    [ref, sheetBodyRef],
  )
  return (
    <div
      ref={setBodyRef}
      data-sheet-body=""
      className={cn(
        'min-h-0 flex-1 overflow-auto overscroll-contain scroll-py-2 px-5 pb-8 guide-mobile:px-3',
        !flush && 'pt-3',
        className,
      )}
      {...props}
    />
  )
}

/**
 * SSR-friendly non-modal side sheet overlaid at the right edge so readers can
 * inspect node details or progress while still panning and clicking the chart.
 */
export function SideSheet({
  ref,
  bodyRef,
  historyNav,
  bookmarkAction,
  locateAction,
  fallbackFocus,
  flush,
  scrollable = true,
  label,
  closeLabel,
  onClose,
  className,
  children,
  ...props
}: SideSheetProps) {
  const sheet = React.useRef<HTMLDivElement>(null)
  React.useImperativeHandle(ref, () => sheet.current!, [])
  const closeFocusedSheet = React.useEffectEvent(onClose)
  React.useEffect(() => {
    // Run before Radix's document capture listener without canceling the native Escape action.
    function guardNativeEscape(event: KeyboardEvent) {
      if (event.key !== 'Escape') return
      if (isImeKey(event)) {
        event.stopPropagation()
        return
      }
      const { target } = event
      if (!(target instanceof HTMLSelectElement && CSS.supports('selector(:open)') && target.matches(':open'))) {
        // Radix sends Escape to the newest layer regardless of which sheet has focus.
        if (
          target instanceof Element &&
          target.closest('[role="dialog"]') === sheet.current &&
          sheet.current?.parentElement?.dataset.split === 'true' &&
          !event.defaultPrevented &&
          !document.querySelector('[role="dialog"][aria-modal="true"]')
        ) {
          event.preventDefault()
          event.stopPropagation()
          closeFocusedSheet()
        }
        return
      }
      event.stopPropagation()
      // Chromium can deliver Escape to the page without dismissing the native popup.
      requestAnimationFrame(() => {
        if (document.activeElement === target && target.matches(':open')) {
          target.blur()
          target.focus({ preventScroll: true })
        }
      })
    }
    window.addEventListener('keydown', guardNativeEscape, { capture: true })
    return () => window.removeEventListener('keydown', guardNativeEscape, { capture: true })
  }, [])
  React.useLayoutEffect(() => {
    const opener = document.activeElement
    const element = sheet.current!
    element.focus({ preventScroll: true })
    return () => {
      if (!element.contains(document.activeElement)) return
      const target = fallbackFocus ? document.querySelector<HTMLElement>(fallbackFocus) : null
      if (target) {
        target.focus({ preventScroll: true })
      } else if (opener instanceof HTMLElement && opener !== document.body && opener.isConnected) {
        opener.focus({ preventScroll: true })
      }
    }
  }, [fallbackFocus])
  return (
    <Dialog.Root open modal={false}>
      <Dialog.Content
        ref={sheet}
        aria-modal="false"
        aria-describedby={undefined}
        onInteractOutside={(event) => event.preventDefault()}
        onPointerDownOutside={(event) => event.preventDefault()}
        onOpenAutoFocus={(event) => event.preventDefault()}
        onCloseAutoFocus={(event) => event.preventDefault()}
        onEscapeKeyDown={(event) => {
          const targetDialog = event.target instanceof Element && event.target.closest('[role="dialog"]')
          if (targetDialog && targetDialog !== sheet.current) return
          if (document.querySelector('[role="dialog"][aria-modal="true"]')) return
          event.preventDefault()
          onClose()
        }}
        className={cn(
          'drawer motion-sheet guide-desktop:absolute guide-desktop:inset-y-0 guide-desktop:right-0 guide-desktop:row-start-3 guide-desktop:row-end-4 z-(--z-sheet) flex min-h-0 flex-col border-l border-[var(--border-soft)] bg-white/98 leading-[1.65] shadow-[-10px_0_32px_rgba(27,43,58,0.09)] backdrop-blur-md guide-desktop:w-[var(--sheet-width)] guide-mobile:fixed guide-mobile:inset-x-0 guide-mobile:bottom-0 guide-mobile:max-h-[58dvh] guide-mobile:w-full guide-mobile:rounded-t-2xl guide-mobile:border-t guide-mobile:border-l-0 guide-mobile:border-t-[var(--border-strong)] guide-mobile:shadow-[0_-10px_30px_rgba(27,43,58,0.14)]',
          className,
        )}
        {...props}
      >
        <div className="hidden justify-center pt-2 pb-0.5 guide-mobile:flex" aria-hidden="true">
          <span className="h-1 w-10 rounded-full bg-[#c5d3e0]" />
        </div>
        <SheetHeader
          bookmarkAction={bookmarkAction}
          locateAction={locateAction}
          historyNav={historyNav}
          label={label}
          closeLabel={closeLabel}
          onClose={onClose}
        />
        {scrollable ? (
          <SideSheetBody ref={bodyRef} flush={flush}>
            {children}
          </SideSheetBody>
        ) : (
          <SideSheetBodyRefContext value={bodyRef}>
            <div className="flex min-h-0 flex-1 flex-col overflow-hidden">{children}</div>
          </SideSheetBodyRefContext>
        )}
      </Dialog.Content>
    </Dialog.Root>
  )
}

function SheetHeader({ historyNav, bookmarkAction, locateAction, label, closeLabel, onClose }: SideSheetProps) {
  const actionClass =
    'shrink-0 h-7 w-7 rounded-lg bg-white/95 p-0 text-muted-foreground shadow-xs hover:text-foreground guide-mobile:h-9 guide-mobile:w-9'
  return (
    <div className="flex shrink-0 items-center justify-between gap-2 border-b border-border bg-white px-4 py-2">
      <Dialog.Title className="mr-auto text-base font-semibold text-[var(--accent-sky-deep)]">{label}</Dialog.Title>
      {historyNav && (
        <div
          role="group"
          className="flex divide-x divide-border overflow-hidden rounded-lg border border-border bg-white/95 shadow-xs"
        >
          {(
            [
              [ChevronLeft, historyNav.backLabel, historyNav.onBack],
              [ChevronRight, historyNav.forwardLabel, historyNav.onForward],
            ] as const
          ).map(([Icon, title, move]) => (
            <Button
              key={title}
              variant="ghost"
              size="icon"
              aria-label={title}
              title={title}
              disabled={!move}
              onClick={move}
              className="-my-px h-7 w-7 rounded-none p-0 first:border-r text-[var(--accent-sky-deep)] focus-visible:-outline-offset-2 disabled:opacity-30 guide-mobile:h-9 guide-mobile:w-9"
            >
              <Icon size={15} aria-hidden />
            </Button>
          ))}
        </div>
      )}
      {bookmarkAction && (
        <Button
          variant="outline"
          size="icon"
          className={cn(
            actionClass,
            'aria-pressed:border-[var(--accent-sky-border)] aria-pressed:bg-[var(--accent-sky-soft)] aria-pressed:text-[var(--accent-sky-deep)]',
          )}
          data-reading-bookmark
          aria-label={bookmarkAction.label}
          title={bookmarkAction.label}
          aria-pressed={bookmarkAction.pressed}
          onClick={bookmarkAction.onToggle}
        >
          <Pin size={15} aria-hidden />
        </Button>
      )}
      {locateAction && (
        <Button
          variant="outline"
          size="icon"
          className={actionClass}
          aria-label={locateAction.label}
          title={locateAction.label}
          onClick={locateAction.onLocate}
        >
          <LocateFixed size={15} aria-hidden />
        </Button>
      )}
      <Button
        variant="outline"
        size="icon"
        className={cn('close', actionClass)}
        aria-label={closeLabel}
        onClick={onClose}
      >
        <X size={15} strokeWidth={2} aria-hidden="true" />
      </Button>
    </div>
  )
}
