import type { Meta, StoryObj } from '@storybook/react-vite'
import { Circle, MessageSquareText, Minus, Plus } from 'lucide-react'
import { Badge } from '@/components/ui/badge'

const meta = {
  title: 'Primitives/Badge',
  component: Badge,
  args: {
    children: 'Badge',
    variant: 'secondary',
  },
  argTypes: {
    variant: {
      control: 'select',
      options: ['default', 'secondary', 'outline', 'enter', 'exit', 'untrigger', 'note'],
    },
  },
} satisfies Meta<typeof Badge>

export default meta
type Story = StoryObj<typeof meta>

export const Playground: Story = {}

export const IconPadding: Story = {
  render: () => (
    <div className="flex items-center gap-3">
      <Badge>Note</Badge>
      <Badge icon="leading">
        <MessageSquareText size={12} />
        Note
      </Badge>
      <Badge icon="trailing">
        Note
        <MessageSquareText size={12} />
      </Badge>
      <Badge aria-label="Note">
        <MessageSquareText size={12} aria-hidden="true" />
      </Badge>
    </div>
  ),
}

export const RouteEffects: Story = {
  render: () => (
    <div style={{ display: 'flex', flexWrap: 'wrap', gap: 8, alignItems: 'center' }}>
      <Badge icon="leading" variant="enter">
        <Plus size={10} strokeWidth={2.6} aria-hidden="true" />
        Enter route
      </Badge>
      <Badge icon="leading" variant="exit">
        <Minus size={10} strokeWidth={2.6} aria-hidden="true" />
        Exit route
      </Badge>
      <Badge icon="leading" variant="untrigger">
        <Circle size={8} strokeWidth={2.4} aria-hidden="true" />
        Untrigger
      </Badge>
      <Badge icon="leading" variant="note">
        <MessageSquareText size={10} strokeWidth={2.2} aria-hidden="true" />
        Note
      </Badge>
    </div>
  ),
}

export const AllVariants: Story = {
  render: () => (
    <div style={{ display: 'flex', flexWrap: 'wrap', gap: 8 }}>
      {(['default', 'secondary', 'outline', 'enter', 'exit', 'untrigger', 'note'] as const).map((variant) => (
        <Badge key={variant} variant={variant}>
          {variant}
        </Badge>
      ))}
    </div>
  ),
}
