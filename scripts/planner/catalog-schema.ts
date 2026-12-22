import { z } from 'zod'

const label = z.string().trim().min(1)
const aliases = z.array(label)
const achievement = z.strictObject({ title: label, description: label })
const pages = z.enum(['home', 'timeline', 'staff', 'buy', 'about'])

export const catalogSchema = z.strictObject({
  achievements: z.record(label, achievement.extend({ safeAliases: aliases.optional() })),
  eventAliases: z.record(label, label),
  introCard: z.strictObject({ title: label, subtitle: label }),
  editorial: z.record(
    pages,
    z.strictObject({
      title: label,
      description: label,
      cardTitle: label.optional(),
      cardSubtitle: label,
    }),
  ),
  discovery: z.record(pages.or(z.literal('intro')), label),
  markdown: z.strictObject({
    warning: label,
    upstream: label,
    credit: label,
    llmPolicyNotice: label,
    locale: label,
    sectionId: label,
    route: label,
    canonicalSource: label,
  }),
})

export type Catalog = z.infer<typeof catalogSchema>
