import { z } from 'zod'

const label = z.string().trim().min(1)
const aliases = z.array(label)
const achievement = z.strictObject({ title: label, description: label })
const pages = z.enum(['home', 'timeline', 'staff', 'buy', 'about'])

export const endingMetaSchema = z.strictObject({
  endings: z.record(label, z.enum(['guideNote', 'spoilerNote'])),
  maskedNodes: aliases.refine((ids) => ids.length === new Set(ids).size),
})

export const catalogSchema = z.strictObject({
  endings: z.record(
    label,
    z.strictObject({ safeTag: label, guideNote: label.optional(), spoilerNote: label.optional() }),
  ),
  masks: z.record(label, z.strictObject({ maskedTitle: label, safeAliases: aliases })),
  achievements: z.record(label, achievement.extend({ safeAliases: aliases.optional() })),
  hiddenAchievement: achievement,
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
  markdown: z.strictObject({ warning: label, upstream: label }),
})

export type Catalog = z.infer<typeof catalogSchema>
