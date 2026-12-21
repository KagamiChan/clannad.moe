import { useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { RouterContextProvider } from '@tanstack/react-router'
import { SearchSpotlight } from '../search-spotlight'
import { storyRouter } from './node-example-loader'
import { storyLocale } from './story-locale'

export default { title: 'Guide/SearchSpotlight' } satisfies Meta

export const LocalizedSearch: StoryObj = {
  render: function Search(_, { globals }) {
    const [open, setOpen] = useState(true)
    const close = () => setOpen(false)
    return (
      <RouterContextProvider router={storyRouter}>
        <SearchSpotlight
          lang={storyLocale(globals)}
          spoilerShield
          open={open}
          onOpenChange={setOpen}
          onJump={close}
          onProgress={close}
        />
      </RouterContextProvider>
    )
  },
}
