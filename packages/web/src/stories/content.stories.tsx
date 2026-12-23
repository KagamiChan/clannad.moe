import type { Meta, StoryObj } from '@storybook/react-vite'
import { aboutMdxComponents } from '../content/about-image'
import About from '../content/about.en.mdx'
import Buy from '../content/buy.en.mdx'
import { ContentProse } from '../content/components'
import { EditionCard, RelatedReleases } from '../content/edition-card'
import { TimelineList } from '../content/timeline-list'
import Timeline from '../content/timeline.en.mdx'

const meta = {
  title: 'Site/MDX content',
  component: ContentProse,
} satisfies Meta<typeof ContentProse>

export default meta
type Story = StoryObj<typeof meta>

export const ReleaseTimeline: Story = {
  args: { Content: Timeline, lang: 'en', components: { TimelineList } },
}

export const StoreEditions: Story = {
  args: { Content: Buy, lang: 'en', components: { EditionCard, RelatedReleases } },
}

export const AboutFolio: Story = {
  args: { Content: About, lang: 'en', components: aboutMdxComponents },
}
