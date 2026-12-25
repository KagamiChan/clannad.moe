import type {
  ChoiceRef,
  CommentSelectSegment,
  EventCharacterKey,
  EventMarkKey,
  GraduationAttendanceKey,
  GraphNode,
  OptionGroupEventClaim,
  Section,
} from './types.ts'

export const EVENT_MARK_KEYS = [
  '64HIT',
  'Spell',
  'Basketball',
  'FakeGF',
  'Master',
  'Impression',
  'Baseball',
  'Graduation',
] as const

export function deriveOptionEventNote(
  events: readonly boolean[],
  core: Readonly<Record<string, string>> | undefined,
  eventMarks: readonly string[] = EVENT_MARK_KEYS,
): string {
  const template = core?.['formula.atLeastPoint']
  if (!template) return ''
  const active = eventMarks.filter((_, i) => Boolean(events[i]))
  if (active.length !== 1) return ''
  const label = core?.['event.' + active[0] + '.label']
  return label ? template.replace('{event}', label) : ''
}

const ENGLISH_MONTHS: Readonly<Record<number, string>> = {
  4: 'April',
  5: 'May',
}

export type EventClaimRenderContext = {
  core?: Readonly<Record<string, string>>
  resolveNode?: (ref: ChoiceRef) => string
  routeText?: (routeId: string) => string
}

export function eventClaimNodeRefs(claim: OptionGroupEventClaim): ChoiceRef[] {
  switch (claim.kind) {
    case 'participates':
      return [
        ...(claim.eventRefs ?? []),
        claim.conditionRef,
        claim.conditionMenuRef,
        claim.unlockMenuRef,
        claim.unlockChoiceRef,
        claim.followUpRef,
        claim.blockedByRef,
      ].filter((ref): ref is ChoiceRef => Boolean(ref))
    case 'necessity':
      return [claim.prereqRef, claim.choiceRef, claim.outcomeRef, claim.blockedByRef, claim.eventRef].filter(
        (ref): ref is ChoiceRef => Boolean(ref),
      )
    case 'bypass':
      return [claim.bypassRef, claim.bypassMenuRef, claim.keepChoiceRef, claim.keepOutcomeRef, claim.eventRef].filter(
        (ref): ref is ChoiceRef => Boolean(ref),
      )
    case 'priority':
      return [
        claim.conditionRef,
        claim.secondConditionRef,
        claim.detailRef,
        claim.defaultRef,
        claim.skippedRef,
        claim.eventRef,
      ].filter((ref): ref is ChoiceRef => Boolean(ref))
    case 'excludes':
      return [claim.eventRef].filter((ref): ref is ChoiceRef => Boolean(ref))
  }
}

function mergeSegments(segments: CommentSelectSegment[]): CommentSelectSegment[] {
  const merged: CommentSelectSegment[] = []
  for (const seg of segments) {
    if (seg.kind === 'text' && !seg.text) continue
    const prev = merged[merged.length - 1]
    if (seg.kind === 'text' && prev?.kind === 'text') prev.text += seg.text
    else merged.push(seg.kind === 'text' ? { kind: 'text', text: seg.text } : seg)
  }
  return merged
}

function joinSegmentLists(
  items: CommentSelectSegment[][],
  sep: string,
  listTwo: string,
  listLast: string,
): CommentSelectSegment[] {
  if (items.length === 0) return []
  if (items.length === 1) return items[0]
  if (items.length === 2) return [...items[0], { kind: 'text', text: listTwo }, ...items[1]]
  const out: CommentSelectSegment[] = []
  items.forEach((item, index) => {
    if (index > 0) {
      out.push({ kind: 'text', text: index === items.length - 1 ? listLast : sep })
    }
    out.push(...item)
  })
  return out
}

function fillTemplate(
  template: string,
  slots: Readonly<Record<string, CommentSelectSegment[]>>,
): CommentSelectSegment[] {
  const out: CommentSelectSegment[] = []
  let cursor = 0
  for (const match of template.matchAll(/\{([a-zA-Z0-9_]+)\}/g)) {
    const start = match.index ?? 0
    if (start > cursor) out.push({ kind: 'text', text: template.slice(cursor, start) })
    const key = match[1]
    const replacement = slots[key]
    if (replacement) out.push(...replacement)
    cursor = start + match[0].length
  }
  if (cursor < template.length) out.push({ kind: 'text', text: template.slice(cursor) })
  return out
}

function attendanceCharacters(attendance: GraduationAttendanceKey): EventCharacterKey[] {
  switch (attendance) {
    case 'tomoyo':
      return ['tomoyo']
    case 'twins':
      return ['kyou', 'ryou']
    case 'meiAndMisae':
      return ['mei', 'misae']
    case 'misae':
      return ['misae']
    case 'koukoSchool':
    case 'koukoStory':
      return ['kouko']
  }
}

export function renderEventClaims(
  claims: readonly OptionGroupEventClaim[],
  context: EventClaimRenderContext = {},
): { eventNote: string; eventNoteSegments?: CommentSelectSegment[] } {
  const core = context.core
  if (!core || !claims.length) return { eventNote: '', eventNoteSegments: undefined }

  const listSep = core['eventClaim.listSep'] ?? ', '
  const listTwo = core['eventClaim.listTwo'] ?? listSep
  const listLast = core['eventClaim.listLast'] ?? listSep
  const sentenceSep = core['eventClaim.sentenceSep'] ?? ''

  const textSeg = (value: string): CommentSelectSegment[] => (value ? [{ kind: 'text', text: value }] : [])
  const nodeSeg = (ref: ChoiceRef): CommentSelectSegment[] => [
    { kind: 'ref', ref: { kind: 'node', ...ref }, text: context.resolveNode?.(ref) ?? ref.nodeId },
  ]
  const routeSeg = (routeId: string): CommentSelectSegment[] => [
    { kind: 'ref', ref: { kind: 'route', routeId }, text: context.routeText?.(routeId) ?? routeId },
  ]
  const charLabel = (char: EventCharacterKey) => core['badge.' + char + '.label'] ?? char
  const charsSeg = (chars: readonly EventCharacterKey[]): CommentSelectSegment[] =>
    joinSegmentLists(
      chars.map((c) => textSeg(charLabel(c))),
      listSep,
      listTwo,
      listLast,
    )
  const formatDate = (raw: string): CommentSelectSegment[] => {
    const [m, d] = raw.split('/').map(Number)
    const fmt = core['eventClaim.dateFmt'] ?? '{month}/{day}'
    return textSeg(
      fmt
        .replace('{month}', String(m))
        .replace('{day}', String(d))
        .replace('{monthName}', ENGLISH_MONTHS[m] ?? String(m)),
    )
  }
  const eventItemsFor = (event: EventMarkKey, refs?: readonly ChoiceRef[]): CommentSelectSegment[][] => {
    if (refs?.length) return refs.map(nodeSeg)
    if (event === 'Baseball' && core['eventClaim.baseballName']) return [textSeg(core['eventClaim.baseballName'])]
    return [textSeg(core['event.' + event + '.label'] ?? event)]
  }
  const eventSeg = (event: EventMarkKey, ref?: ChoiceRef): CommentSelectSegment[] =>
    ref
      ? nodeSeg(ref)
      : event === 'Baseball' && core['eventClaim.baseballName']
        ? textSeg(core['eventClaim.baseballName'])
        : textSeg(core['event.' + event + '.label'] ?? event)

  const isSimpleParticipates = (claim: OptionGroupEventClaim): boolean =>
    claim.kind === 'participates' &&
    (claim.role === undefined || claim.role === 'candidate') &&
    !claim.conditionRef &&
    !claim.conditionMenuRef &&
    !claim.unlockMenuRef &&
    !claim.unlockChoiceRef &&
    !claim.followUpRef &&
    !claim.routeExitIds?.length &&
    !claim.blockedByRef

  const sentences: CommentSelectSegment[][] = []
  let i = 0
  while (i < claims.length) {
    const claim = claims[i]
    if (claim.kind === 'participates' && isSimpleParticipates(claim)) {
      const chars = claim.attendance ? attendanceCharacters(claim.attendance) : [claim.character!]
      const groupKey = `${chars.join(',')}|${claim.mode}|${claim.role ?? ''}`
      const eventItems: CommentSelectSegment[][] = [...eventItemsFor(claim.event, claim.eventRefs)]
      let j = i + 1
      while (j < claims.length && isSimpleParticipates(claims[j])) {
        const next = claims[j] as Extract<OptionGroupEventClaim, { kind: 'participates' }>
        const nextChars = next.attendance ? attendanceCharacters(next.attendance) : [next.character!]
        const nextKey = `${nextChars.join(',')}|${next.mode}|${next.role ?? ''}`
        if (nextKey !== groupKey) break
        eventItems.push(...eventItemsFor(next.event, next.eventRefs))
        j++
      }
      const tmplKey =
        claim.role === 'candidate'
          ? 'eventClaim.participates.candidate'
          : claim.mode === 'guaranteed'
            ? 'eventClaim.participates.guaranteed'
            : 'eventClaim.participates.conditional'
      const tmpl = core[tmplKey] ?? ''
      sentences.push(
        fillTemplate(tmpl, {
          char: charsSeg(chars),
          events: joinSegmentLists(eventItems, listSep, listTwo, listLast),
        }),
      )
      i = j
      continue
    }

    switch (claim.kind) {
      case 'participates': {
        const chars = claim.attendance ? attendanceCharacters(claim.attendance) : [claim.character!]
        const events = joinSegmentLists(eventItemsFor(claim.event, claim.eventRefs), listSep, listTwo, listLast)
        if (claim.role === 'adds8Hits') {
          const tmpl = claim.followUpRef
            ? (core['eventClaim.participates.adds8HitsFollowUp'] ?? '')
            : (core['eventClaim.participates.adds8Hits'] ?? '')
          sentences.push(
            fillTemplate(tmpl, {
              events,
              followUp: claim.followUpRef ? nodeSeg(claim.followUpRef) : [],
            }),
          )
        } else if (claim.role === 'startsEvent') {
          sentences.push(fillTemplate(core['eventClaim.participates.startsEvent'] ?? '', { events }))
        } else if (claim.role === 'changesEvent') {
          sentences.push(fillTemplate(core['eventClaim.participates.changesEvent'] ?? '', { events }))
        } else if (claim.role === 'unlocksChoice' && claim.unlockMenuRef && claim.unlockChoiceRef) {
          sentences.push(
            fillTemplate(core['eventClaim.participates.unlocksChoice'] ?? '', {
              menu: nodeSeg(claim.unlockMenuRef),
              choice: nodeSeg(claim.unlockChoiceRef),
            }),
          )
        } else if (claim.role === 'sceneA' || claim.role === 'sceneB') {
          const tmpl =
            claim.role === 'sceneA'
              ? (core['eventClaim.participates.sceneA'] ?? '')
              : (core['eventClaim.participates.sceneB'] ?? '')
          sentences.push(fillTemplate(tmpl, { char: charsSeg(chars), events }))
        } else if (claim.routeExitIds?.length && claim.conditionRef) {
          sentences.push(
            fillTemplate(core['eventClaim.participates.withRouteExit'] ?? '', {
              routes: joinSegmentLists(claim.routeExitIds.map(routeSeg), listSep, listTwo, listLast),
              cond: nodeSeg(claim.conditionRef),
              char: charsSeg(chars),
              events,
            }),
          )
        } else if (claim.conditionRef && claim.conditionMenuRef && claim.conditionDate) {
          sentences.push(
            fillTemplate(core['eventClaim.participates.withCondMenuDate'] ?? '', {
              date: formatDate(claim.conditionDate),
              menu: nodeSeg(claim.conditionMenuRef),
              cond: nodeSeg(claim.conditionRef),
              char: charsSeg(chars),
              events,
            }),
          )
        } else if (claim.conditionRef && claim.conditionDate) {
          sentences.push(
            fillTemplate(core['eventClaim.participates.withCondDate'] ?? '', {
              date: formatDate(claim.conditionDate),
              cond: nodeSeg(claim.conditionRef),
              char: charsSeg(chars),
              events,
            }),
          )
        } else if (claim.conditionRef) {
          sentences.push(
            fillTemplate(core['eventClaim.participates.withCond'] ?? '', {
              cond: nodeSeg(claim.conditionRef),
              char: charsSeg(chars),
              events,
            }),
          )
        } else {
          const tmpl =
            claim.mode === 'guaranteed'
              ? (core['eventClaim.participates.guaranteed'] ?? '')
              : (core['eventClaim.participates.conditional'] ?? '')
          sentences.push(fillTemplate(tmpl, { char: charsSeg(chars), events }))
        }
        break
      }
      case 'necessity': {
        const event = eventSeg(claim.event, claim.eventRef)
        if (
          claim.role === 'rejoin' &&
          claim.prereqRef &&
          claim.prereqDate &&
          claim.prereqRouteExitIds?.length &&
          claim.choiceRef &&
          claim.choiceDate &&
          claim.outcomeRef &&
          claim.blockedByRef
        ) {
          sentences.push(
            fillTemplate(core['eventClaim.necessity.rejoin'] ?? '', {
              prereqDate: formatDate(claim.prereqDate),
              prereq: nodeSeg(claim.prereqRef),
              routes: joinSegmentLists(claim.prereqRouteExitIds.map(routeSeg), listSep, listTwo, listLast),
              choiceDate: formatDate(claim.choiceDate),
              choice: nodeSeg(claim.choiceRef),
              outcome: nodeSeg(claim.outcomeRef),
              event,
              blocked: nodeSeg(claim.blockedByRef),
            }),
          )
        } else if (claim.scope === 'ifMenuVisited') {
          sentences.push(fillTemplate(core['eventClaim.necessity.ifMenuVisited'] ?? '', { event }))
        } else {
          const key =
            claim.role === 'enter'
              ? 'eventClaim.necessity.alwaysEnter'
              : claim.role === 'continue'
                ? 'eventClaim.necessity.alwaysContinue'
                : claim.role === 'trigger'
                  ? 'eventClaim.necessity.alwaysTrigger'
                  : 'eventClaim.necessity.always'
          sentences.push(fillTemplate(core[key] ?? '', { event }))
        }
        break
      }
      case 'bypass': {
        const event = eventSeg(claim.event, claim.eventRef)
        if (claim.role === 'redundant') {
          if (claim.keepChoiceRef && claim.keepOutcomeRef) {
            sentences.push(
              fillTemplate(core['eventClaim.bypass.redundantKeep'] ?? '', {
                bypass: nodeSeg(claim.bypassRef),
                event,
                keepChoice: nodeSeg(claim.keepChoiceRef),
                outcome: nodeSeg(claim.keepOutcomeRef),
              }),
            )
          } else if (claim.bypassMenuRef && claim.bypassDate) {
            sentences.push(
              fillTemplate(core['eventClaim.bypass.redundantMenu'] ?? '', {
                date: formatDate(claim.bypassDate),
                menu: nodeSeg(claim.bypassMenuRef),
                bypass: nodeSeg(claim.bypassRef),
                event,
              }),
            )
          } else {
            sentences.push(
              fillTemplate(core['eventClaim.bypass.redundant'] ?? '', {
                bypass: nodeSeg(claim.bypassRef),
                event,
              }),
            )
          }
        } else {
          const chars = claim.attendance ? attendanceCharacters(claim.attendance) : ['misae' as EventCharacterKey]
          const key = claim.preferred ? 'eventClaim.bypass.alternativePreferred' : 'eventClaim.bypass.alternative'
          sentences.push(
            fillTemplate(core[key] ?? '', {
              char: charsSeg(chars),
              event,
            }),
          )
        }
        break
      }
      case 'priority': {
        const event = eventSeg(claim.event, claim.eventRef)
        if (
          claim.event === 'Basketball' &&
          claim.secondConditionRef &&
          claim.secondConditionDate &&
          claim.conditionDate &&
          claim.defaultRef &&
          claim.detailRef &&
          claim.skippedRef
        ) {
          sentences.push(
            fillTemplate(core['eventClaim.priority.basketballFull'] ?? '', {
              default: nodeSeg(claim.defaultRef),
              higher: textSeg(charLabel(claim.higher)),
              lower: textSeg(charLabel(claim.lower)),
              lowerAlt: textSeg(charLabel(claim.lowerAlt ?? claim.lower)),
              date: formatDate(claim.conditionDate),
              cond: nodeSeg(claim.conditionRef),
              date2: formatDate(claim.secondConditionDate),
              cond2: nodeSeg(claim.secondConditionRef),
              detail: nodeSeg(claim.detailRef),
              skipped: nodeSeg(claim.skippedRef),
            }),
          )
        } else if (claim.event === 'Basketball' && claim.conditionDate) {
          sentences.push(
            fillTemplate(core['eventClaim.priority.basketball'] ?? '', {
              date: formatDate(claim.conditionDate),
              cond: nodeSeg(claim.conditionRef),
              higher: textSeg(charLabel(claim.higher)),
              lower: textSeg(charLabel(claim.lower)),
              lowerAlt: textSeg(charLabel(claim.lowerAlt ?? claim.lower)),
            }),
          )
        } else {
          sentences.push(
            fillTemplate(core['eventClaim.priority.simple'] ?? '', {
              event,
              higher: textSeg(charLabel(claim.higher)),
              lower: textSeg(charLabel(claim.lower)),
            }),
          )
        }
        break
      }
      case 'excludes': {
        sentences.push(
          fillTemplate(core['eventClaim.excludes'] ?? '', {
            event: eventSeg(claim.event, claim.eventRef),
            char: textSeg(charLabel(claim.character)),
          }),
        )
        break
      }
    }
    i++
  }

  const combined: CommentSelectSegment[] = []
  sentences.forEach((sentence, idx) => {
    if (idx > 0 && sentenceSep) combined.push({ kind: 'text', text: sentenceSep })
    combined.push(...sentence)
  })
  const merged = mergeSegments(combined)
  const eventNote = merged.map((seg) => seg.text).join('')
  const hasRef = merged.some((seg) => seg.kind === 'ref')
  return { eventNote, eventNoteSegments: hasRef ? merged : undefined }
}

type CommentOptionGroup = NonNullable<GraphNode['comment']>['optionGroups'][number]

export type OptionAttribution = {
  eventMarksByNode: Map<string, string[]>
  /** Groups whose special-event marks/note belong to the target child card. */
  attributedGroupsByNode: Map<string, CommentOptionGroup[]>
  /** Multi-step paths and choices without a unique direct child. */
  pathGroupsByParent: Map<string, CommentOptionGroup[]>
}

export function hasRemainingCommentBody(
  node: GraphNode,
  pathGroups: CommentOptionGroup[],
  includeMarks = true,
): boolean {
  const c = node.comment
  if (!c) return false
  if (c.summary || c.caution || node.formulaRules?.length || c.rules?.length || c.selectSegments.length > 0) return true
  if (pathGroups.length > 0) return true
  if (!c.optionGroups.length && (c.eventNote || (includeMarks && c.events.some(Boolean)))) return true
  return false
}

export function buildOptionAttribution(data: Section, eventMarks: readonly string[]): OptionAttribution {
  const marksMap = new Map<string, Set<string>>()
  const attributedGroupsByNode = new Map<string, CommentOptionGroup[]>()
  const pathGroupsByParent = new Map<string, CommentOptionGroup[]>()

  const addMark = (nodeId: string, mark: string) => {
    let set = marksMap.get(nodeId)
    if (!set) {
      set = new Set()
      marksMap.set(nodeId, set)
    }
    set.add(mark)
  }
  const addGroup = (targetMap: Map<string, CommentOptionGroup[]>, nodeId: string, group: CommentOptionGroup) => {
    const list = targetMap.get(nodeId)
    if (list) list.push(group)
    else targetMap.set(nodeId, [group])
  }

  const nodeById = new Map(data.nodes.map((node) => [node.id, node]))
  const outgoing = new Map<string, GraphNode[]>()
  for (const edge of data.edges) {
    const target = nodeById.get(edge.to)
    if (!target) continue
    const list = outgoing.get(edge.from)
    if (list) list.push(target)
    else outgoing.set(edge.from, [target])
  }

  for (const node of data.nodes) {
    const c = node.comment
    if (!c) continue
    const children = outgoing.get(node.id) ?? []
    const groups = c.optionGroups ?? []

    for (const group of groups) {
      const marks = eventMarks.filter((_, i) => Boolean(group.events?.[i]))
      if (group.choices.length > 1) {
        addGroup(pathGroupsByParent, node.id, group)
        for (const mark of marks) addMark(node.id, mark)
        continue
      }

      const matchedChildren = new Set<GraphNode>()
      for (const ch of group.choices) {
        // A linked chip names its canonical card directly. Trust that target
        // instead of re-matching by text, so two options with identical wording
        // can never swap their event attribution.
        if (ch.ref) {
          if (ch.ref.sectionId !== data.sectionId) continue
          const child = children.find((candidate) => candidate.id === ch.ref!.nodeId)
          if (child) matchedChildren.add(child)
          continue
        }
        const chText = ch.text.trim()
        if (!chText) continue
        for (const child of children) {
          if (child.text.trim() === chText) matchedChildren.add(child)
        }
      }

      if (matchedChildren.size === 1) {
        const [child] = matchedChildren
        addGroup(attributedGroupsByNode, child.id, group)
        for (const mark of marks) addMark(child.id, mark)
      } else {
        addGroup(pathGroupsByParent, node.id, group)
        for (const mark of marks) addMark(node.id, mark)
      }
    }

    if (!groups.length && c.events?.some(Boolean)) {
      for (let i = 0; i < eventMarks.length; i++) {
        if (c.events[i]) addMark(node.id, eventMarks[i])
      }
    }
  }

  return {
    eventMarksByNode: new Map([...marksMap.entries()].map(([id, set]) => [id, [...set].sort()])),
    attributedGroupsByNode,
    pathGroupsByParent,
  }
}
