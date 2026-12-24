import { useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { RouterContextProvider } from '@tanstack/react-router'
import { Button } from '@/components/ui/button'
import { SideSheet } from '@/components/ui/sheet'
import { m } from '../i18n'
import { NodeDetailPanel } from '../node-detail-panel'
import { displayKinds } from '../presentation'
import { loadExamples, storyRouter, type Example } from './node-example-loader'
import { storyLocale } from './story-locale'

export default {
  title: 'Primitives/SideSheet',
  loaders: [
    async ({ globals }) => ({
      visits: await loadExamples(['apr21_0540', 'apr20_0290', 'apr20_0270'], storyLocale(globals)),
    }),
  ],
} satisfies Meta

function SheetDemo({ visits, initialOpen = true }: { visits: Example[]; initialOpen?: boolean }) {
  const [cursor, setCursor] = useState(0)
  const [open, setOpen] = useState(initialOpen)
  const [bookmark, setBookmark] = useState('')
  const current = visits[cursor]
  const id = current.node.id
  const locale = { locale: current.lang }
  return (
    <RouterContextProvider router={storyRouter}>
      <div className="relative min-h-[580px] overflow-hidden rounded-xl border border-border bg-[var(--bg-canvas)]">
        <Button className="m-6" onClick={() => setOpen(true)}>
          {current.node.text}
        </Button>
        {open && (
          <SideSheet
            bookmarkAction={
              displayKinds(current.data).get(id) === 'selection'
                ? {
                    label: (bookmark === id ? m.ui_bookmark_remove : m.ui_bookmark_set)({}, locale),
                    pressed: bookmark === id,
                    onToggle: () => setBookmark(bookmark === id ? '' : id),
                  }
                : undefined
            }
            locateAction={{ label: m.ui_detail_locate({}, locale), onLocate: () => {} }}
            historyNav={{
              backLabel: m.ui_detail_back({}, locale),
              forwardLabel: m.ui_detail_forward({}, locale),
              onBack: cursor > 0 ? () => setCursor(cursor - 1) : undefined,
              onForward: cursor + 1 < visits.length ? () => setCursor(cursor + 1) : undefined,
            }}
            label={m.ui_drawer_label({}, locale)}
            closeLabel={m.ui_close({}, locale)}
            onClose={() => setOpen(false)}
            style={{ position: 'absolute', inset: '0 0 0 auto', height: '100%' }}
          >
            <NodeDetailPanel
              {...current}
              navigateNode={() => {}}
              jumpToNode={(_, id) => {
                const next = visits.findIndex((entry) => entry.node.id === id)
                if (next >= 0) setCursor(next)
              }}
            />
          </SideSheet>
        )}
      </div>
    </RouterContextProvider>
  )
}

export const Default: StoryObj = { render: (_, { loaded }) => <SheetDemo visits={loaded.visits} /> }
export const Closed: StoryObj = { render: (_, { loaded }) => <SheetDemo visits={loaded.visits} initialOpen={false} /> }
