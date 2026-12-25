import { useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { Button } from '@/components/ui/button'
import { CommentBody } from '../comment-body'
import { GuideDialog } from '../guide-dialog'
import { localeSeparator, m, type Lang } from '../i18n'
import { loadExamples, storyRouter } from './node-example-loader'
import { RouterContextProvider } from '@tanstack/react-router'
import { storyLocale } from './story-locale'

const meta = {
  title: 'Guide/GuideDialog & CommentBody',
} satisfies Meta

export default meta
type Story = StoryObj<typeof meta>

export const CommentBodyStory: Story = {
  name: 'CommentBody',
  loaders: [
    async ({ globals }) => ({
      examples: await loadExamples(['misae_0020', 'nagisa_0300'], storyLocale(globals)),
    }),
  ],
  render: (_, { loaded }) => {
    const examples = loaded.examples as Awaited<ReturnType<typeof loadExamples>>
    return (
      <RouterContextProvider router={storyRouter}>
        <div className="flex flex-wrap items-start gap-4">
          {examples.map(({ node, lang }) => (
            <div
              key={node.id}
              className="drawer grid w-[min(420px,100%)] gap-3 rounded-xl border border-border bg-white p-5"
            >
              <h3>
                {m.ui_note_label({}, { locale: lang })}
                {localeSeparator(lang)}
                {node.comment!.title}
              </h3>
              <CommentBody comment={node.comment!} rules={node.derivedRules} lang={lang} />
            </div>
          ))}
        </div>
      </RouterContextProvider>
    )
  },
}

function GuideDialogDemo({ initialOpen = false, lang }: { initialOpen?: boolean; lang: Lang }) {
  const [open, setOpen] = useState(initialOpen)
  return (
    <>
      <GuideDialog open={open} onOpenChange={setOpen} lang={lang}>
        <Button>{m.ui_guide_overlay_btn({}, { locale: lang })}</Button>
      </GuideDialog>
    </>
  )
}

export const GuideDialogStory: Story = {
  name: 'GuideDialog',
  render: (_args, { globals }) => {
    const lang = storyLocale(globals)
    return <GuideDialogDemo initialOpen lang={lang} />
  },
}

export const GuideDialogClosed: Story = {
  name: 'GuideDialog (closed)',
  render: (_args, { globals }) => <GuideDialogDemo lang={storyLocale(globals)} />,
}
