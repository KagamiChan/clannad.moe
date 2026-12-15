import { useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { Button } from '@/components/ui/button'
import { SideSheet } from '@/components/ui/sheet'

const meta = {
  title: 'Primitives/SideSheet',
} satisfies Meta

export default meta
type Story = StoryObj<typeof meta>

function SheetDemo({ initialOpen = true }: { initialOpen?: boolean }) {
  const [cursor, setCursor] = useState(1)
  const [open, setOpen] = useState(initialOpen)
  return (
    <div
      style={{
        position: 'relative',
        minHeight: 460,
        overflow: 'hidden',
        border: '1px solid var(--border-soft)',
        borderRadius: 12,
        background: 'var(--bg-canvas)',
      }}
    >
      <div style={{ padding: 24, display: 'flex', gap: 10 }}>
        <Button onClick={() => setOpen(true)}>Open side sheet</Button>
      </div>
      {open && (
        <SideSheet
          historyNav={{
            backLabel: 'Back', forwardLabel: 'Forward',
            onBack: cursor > 0 ? () => setCursor(cursor - 1) : undefined,
            onForward: cursor < 2 ? () => setCursor(cursor + 1) : undefined,
          }}
          label="Node details"
          closeLabel="Close details"
          onClose={() => setOpen(false)}
          style={{ position: 'absolute', inset: '0 0 0 auto', height: '100%' }}
        >
          <small className="block text-[0.78rem] text-[var(--ink-muted)]">April 21</small>
          <h2 className="mt-1.5 mb-2 text-[1.22rem] leading-[1.3] font-semibold tracking-[-0.015em] text-[var(--ink-primary)]">
            {['Approach the school', 'Ask Kyou to come along', 'Return to class'][cursor]}
          </h2>
          <p className="mt-0 mb-2.5 text-[0.9rem]">
            Non-modal reader panel used for node details and progress.
          </p>
          <label className="check my-1.5 flex cursor-pointer items-center gap-2 text-[0.88rem]">
            <input type="checkbox" className="h-[15px] w-[15px] shrink-0 accent-[var(--accent-sky)]" defaultChecked />{' '}
            Mark as walked
          </label>
        </SideSheet>
      )}
    </div>
  )
}

export const Default: Story = {
  render: () => <SheetDemo />,
}

export const Closed: Story = {
  render: () => <SheetDemo initialOpen={false} />,
}
