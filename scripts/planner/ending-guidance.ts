import { optionEndingExclusions } from '@clannad/core/option-events'
import { formulaRefs } from '@clannad/core/condition-formula'
import type { GuidanceContext } from './route-guidance.ts'

/** The live questions share their first two continuations. The third
answer changes after the April 18 refusal, as checked by lunchSubstitution. */
function lunchSubstitution(ctx: GuidanceContext) {
  const { menuTable, one, prev, pick, note, ref, route } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const lunch = (key: string) => {
    const m = one(
      menuTable.bindings.filter((b) => b.role === 'live-choice' && b.scriptMenuId === key),
      key,
    )
    const [library, club, third] = m.choiceNodes
    check(m.choiceNodes.length === 3 && library && club && third, 'Missing lunch choices at ' + key)
    return { id: m.parentId, library, club, third }
  }
  const original = lunch('0419:369')
  const changed = lunch('0419:403')
  const refusal = pick(prev(changed.id).id)
  const question = prev(refusal.id)
  const exit = one(
    refusal.routeBadges.filter((b) => b.effect === 'exit'),
    refusal.id,
  )
  check(
    menuTable.bindings.some(
      (m) =>
        m.scriptMenuId === '5418:320' &&
        m.parentId === question.id &&
        m.choiceNodes[0] === refusal.id &&
        m.dateWrites?.some((w) => w.scene === 'seen0418.ss' && w.line === 18),
    ),
    'Missing April 18 reference-room choice',
  )
  note(changed.id, {
    kind: 'select',
    key: 'lunchSubstitution',
    refs: [
      ref(question.id),
      ref(refusal.id),
      route(exit.key),
      ref(changed.library),
      ref(changed.club),
      ref(changed.third),
      ref(original.third),
    ],
  })
}

function walkHome(ctx: GuidanceContext) {
  const { menuTable, get, next, arms, related, one, ref, route, note, section } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const walks = menuTable.bindings.filter((m) => m.role === 'live-choice' && m.scriptMenuId === '0426:271')
  check(walks.length === 2, 'Expected both walks home')
  for (const { parentId, choiceNodes } of walks) {
    const scopes = get(parentId).scriptScopes
    const ends = choiceNodes.map((id) => {
      check(id, 'Missing hallway answer at ' + parentId)
      return next(id)
    })
    const end = ends[0]
    check(ends.length === 2 && ends.every((n) => n.id === end.id), 'Different hallway exits at ' + parentId)
    if (!scopes) {
      const mei = arms(end.id)
      const fight = next(mei.no.id)
      const joined = one(
        related(fight.id).filter((n) => n.scriptPoints?.some((p) => p.branch)),
        fight.id,
      )
      const draw = next(joined.id)
      const bad = arms(next(mei.yes.id).id)
      const game = section(parentId).route
      check(
        game === 'gunfight' && draw.scriptPoints?.some((p) => p.conjunct === 1 && p.line === 515),
        'Missing baseball gate at ' + parentId,
      )
      note(parentId, {
        kind: 'aside',
        key: 'baseballGate',
        refs: [route('fuuko'), ref(next(bad.no.id).id), ref(next(bad.yes.id).id), route(game), ref(draw.id)],
      })
      continue
    }
    check(
      scopes.length > 0 &&
        scopes.every((arm) => arm.some((g) => g.scene === 'seen0425.ss' && g.line === 27 && g.taken)),
      'Missing walk-alone guard at ' + parentId,
    )
    check(
      end.endingKind === 'bad' && end.scriptPoints?.some((p) => p.scene === 'seen0444.ss' && p.line === 164),
      'Invalid walk-alone ending at ' + parentId,
    )
    note(parentId, { kind: 'aside', key: 'aloneEnding', refs: [ref(end.id)] })
  }
}

/** Work backwards from the two recruitment recaps that decide the match.
 * The earlier gunfight losses never reach either recap. */
function baseball(ctx: GuidanceContext) {
  const { sections, one, earlier, sibling, skipCauses, prev, ref, pick, note } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const game = one(
    [...sections.values()].filter((s) => s.route === 'gunfight'),
    'Baseball',
  )
  const win = one(
    game.nodes.filter((n) => n.endingKind === 'good'),
    game.sectionId,
  )
  const second = prev(prev(win.id).id)
  const first = prev(prev(second.id).id)
  const recruit = earlier(first.id)
  const invite = earlier(second.id)
  const entrance = (id: string) => {
    const skip = skipCauses.causes[id]
    check(skip && skip.bypasses === null, 'Missing recruitment gate at ' + id)
    return one(skip.expr.items, id)
  }
  const offer = entrance(recruit.id)
  const helped = entrance(invite.id)
  check(offer.kind === 'picked' && helped.kind === 'observed', 'Invalid recruitment gates')
  const met = prev(offer.parentId)
  const refused = sibling(offer.ref.nodeId)
  note(recruit.id, {
    kind: 'caution',
    key: 'baseballRecruitSkip',
    refs: [earlier(prev(met.id).id).id, pick(sibling(met.id).id).id, offer.parentId, refused.id, recruit.id].map(ref),
  })
  note(invite.id, {
    kind: 'caution',
    key: 'baseballInviteSkip',
    refs: [earlier(helped.parentId).id, pick(sibling(helped.ref.nodeId).id).id, invite.id].map(ref),
  })
}

/** The checklist renders only the available member of a contextual pair.
 * Its other member shares a physical question on an earlier date. */
function forbidden(ctx: GuidanceContext) {
  const { nodes, get, prev, next, one, related, arms, ref, note, earlier, menuTable } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const gate = one(
    [...nodes.values()].filter(
      ({ node: n }) =>
        n.conditionFormula?.kind === 'all' && n.conditionFormula.items.some((i) => i.kind === 'any' && i.contextChoice),
    ),
    'contextual choice',
  ).node
  const f = gate.conditionFormula
  check(f?.kind === 'all', 'Missing requirements at ' + gate.id)
  const pair = f.items.find((i) => i.kind === 'any' && i.contextChoice)
  check(pair?.kind === 'any' && pair.contextChoice, 'Missing contextual choice at ' + gate.id)
  // One required choice is reached through a lunch check that looks back
  // to one of the two dates. The VM verifies that this rules out that visit.
  const dates = formulaRefs(pair)
  const approaches = f.items.flatMap((i) => (i.kind === 'picked' ? related(prev(i.ref.nodeId).id, true) : []))
  const lunchCheck = one(
    approaches.flatMap((arm) =>
      related(arm.id, true).filter(
        (n) =>
          n.conditionFormula &&
          dates.some((d) => d.sectionId === n.conditionRef?.sectionId) &&
          arms(n.id).yes.id === arm.id,
      ),
    ),
    gate.id,
  )
  const lunch = earlier(lunchCheck.id)
  // On the earlier lunch card, the hidden alternative combines the
  // menu entrance with the negation of a choice from a previous day.
  const recap = one(
    ctx
      .section(lunch.id)
      .nodes.filter((n) => n.conditionFormula?.kind === 'any' && n.conditionFormula.contextChoice === lunch.id),
    lunch.id,
  )
  const rule = recap.conditionFormula
  check(rule?.kind === 'any' && rule.items.length === 2, 'Missing lunch alternatives at ' + recap.id)
  const hidden = rule.items.find((i) => i.kind === 'all')
  const question = prev(lunch.id)
  const skip = ctx.skipCauses.causes[question.id]
  check(hidden?.items.length === 2 && skip && skip.bypasses === null, 'Missing lunch gate at ' + question.id)
  const entrance = one(skip.expr.items, question.id)
  const excluded = hidden.items.find((i) => i.kind === 'not')?.expr
  const fallback = arms(recap.id).no
  check(
    entrance.kind === 'picked' &&
      hidden.items.some((i) => i.kind === 'picked' && i.ref.nodeId === entrance.ref.nodeId) &&
      excluded?.kind === 'picked' &&
      fallback.includesSkipped,
    'Wrong lunch prerequisite at ' + recap.id,
  )
  note(recap.id, {
    kind: 'summary',
    key: 'skippedLunch',
    labels: { day: 'section.' + excluded.ref.sectionId + '.title' },
    refs: [
      ref(prev(excluded.ref.nodeId).id),
      ref(excluded.ref.nodeId),
      ref(question.id),
      ref(ctx.pick(fallback.id).id),
    ],
  })
  const later = one(
    dates.filter((r) => r.sectionId !== ctx.section(lunch.id).sectionId),
    gate.id,
  )
  check(dates.length === 2 && later.nodeId === pair.contextChoice, 'Wrong reference-room date at ' + gate.id)
  const answer = get(later.nodeId)
  const revisit = prev(prev(prev(answer.id).id).id)
  const room = prev(revisit.id)
  const meeting = one(
    ctx.section(lunch.id).nodes.filter((n) => n.routeGuidance?.kind === 'encounter'),
    lunch.id,
  )
  const library = one(
    related(meeting.id).filter((n) =>
      n.routeBadges.some(
        (b) => b.effect === 'enter' && lunch.routeBadges.some((l) => l.key === b.key && l.effect === 'enter'),
      ),
    ),
    meeting.id,
  )
  const availability = menuTable.nodes[gate.id]?.availability
  check(availability?.kind === 'all', 'Missing mutually exclusive choices at ' + gate.id)
  const pairRefs = formulaRefs(availability)
  check(pairRefs.length === 2, 'Expected two alternatives at ' + gate.id)
  const yes = arms(gate.id).yes
  const menu = next(yes.id)
  const finish = one(
    related(menu.id).filter((n) => next(n.id).kind === 'quit'),
    menu.id,
  )
  note(gate.id, {
    kind: 'caution',
    key: 'forbiddenPath',
    refs: [
      ...pairRefs.map((r) => r.nodeId),
      library.id,
      lunch.id,
      room.id,
      answer.id,
      yes.id,
      menu.id,
      finish.id,
      next(finish.id).id,
    ].map(ref),
  })
}

function hallway(ctx: GuidanceContext) {
  const { nodes, links, section, one, related, get, note, ref, route, prev, next, pick, sibling } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const optional = one(
    [...nodes.values()].flatMap(({ node }) =>
      (node.comment?.optionGroups ?? []).filter((g) =>
        g.eventRoles?.some((r) => r.event === 'Master' && r.role === 'requiredIfVisited'),
      ),
    ),
    'optional Master menu',
  )
  const wait = get(one(optional.choices, 'optional answer').choiceRef.nodeId)
  const embrace = sibling(wait.id)
  const question = prev(wait.id)
  const split = one(question.endingExclusions ?? [], question.id)
  const keep = one(split.reachableTargets, question.id)
  const splitRoute = section(keep.nodeId).route
  check(
    split.choiceId === embrace.id && splitRoute !== section(question.id).route,
    'Missing route split at ' + question.id,
  )
  const other = one(
    embrace.routeBadges.filter((b) => b.effect === 'enter'),
    embrace.id,
  )
  const fork = one(
    [...nodes.values()].filter(
      ({ node: n }) =>
        n.id !== question.id &&
        n.kind === 'selection' &&
        n.endingExclusions?.some((e) => e.reachableTargets.some((t) => t.nodeId === keep.nodeId)),
    ),
    keep.nodeId,
  ).node
  const ask = one(fork.endingExclusions ?? [], fork.id).choiceId
  check(ask, 'Missing route decision at ' + fork.id)
  const paths = related(keep.nodeId, true)
  const calls = paths
    .map((arm) => pick(arm.id))
    .sort((a, b) => section(a.id).sectionId.localeCompare(section(b.id).sectionId))
  check(calls.length === 2, 'Missing hallway answers at ' + keep.nodeId)
  const loss = one(
    paths.map((n) => next(sibling(n.id).id)).filter((n) => n.endingKind === 'bad'),
    keep.nodeId,
  )
  // The excluded ending has one additional day on which Fuko can be called.
  const excluded = one(split.excludedTargets, question.id)
  const last = one(
    related(excluded.nodeId, true)
      .map((arm) => pick(arm.id))
      .filter((n) => !calls.some((c) => section(c.id) === section(n.id))),
    excluded.nodeId,
  )
  const prank = next(last.id)
  note(question.id, {
    kind: 'select',
    key: 'embrace',
    refs: [ref(embrace.id), route(other.key), ref(prank.id), ref(wait.id), ref(links.Master.nodeId)],
  })
  note(fork.id, {
    kind: 'select',
    key: 'hallway',
    refs: [
      ref(sibling(ask).id),
      route(other.key),
      ref(ask),
      route(splitRoute),
      ref(keep.nodeId),
      ...calls.flatMap((c) => [ref(prev(c.id).id), ref(c.id)]),
      ref(loss.id),
    ],
  })
}

function cat(ctx: GuidanceContext) {
  const { one, section, links, earlier, related, prev, pick, next, ref, note, sibling, arms } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const chapter = section(links['64HIT'].nodeId)
  const clear = one(
    chapter.nodes.filter((n) => n.persistentGuard?.kind === 'flag' && n.persistentGuard.absent),
    chapter.sectionId,
  )
  const offer = prev(clear.id)
  const menu = prev(offer.id)
  const record = earlier(prev(prev(menu.id).id).id)
  const visit = one([...new Set(related(record.id, true).map((n) => prev(n.id)))], record.id)
  const spoke = prev(visit.id)
  const recap = prev(spoke.id)
  const hall = earlier(recap.id)
  const talks = prev(prev(hall.id).id).conditionFormula
  check(talks?.kind === 'all' && talks.items.length === 2, 'Missing conversations before ' + hall.id)
  // The four approaches meet at the same April 18 recap. The three
  // decisions about Yoshino also carry the ending exclusion.
  const approaches = related(recap.id, true)
  const library = one(
    approaches.filter((n) => !optionEndingExclusions(n, prev(n.id)).length),
    recap.id,
  )
  const start = one(
    approaches.filter((n) => prev(n.id).endingExclusions?.some((ex) => ex.choiceId === n.id && !ex.when)),
    recap.id,
  )
  const follow = sibling(start.id)
  const argument = next(follow.id)
  const leave = one(
    related(argument.id).filter((n) => approaches.includes(n)),
    argument.id,
  )
  const stay = sibling(leave.id)
  const work = next(stay.id)
  const decline = one(
    related(work.id).filter((n) => approaches.includes(n)),
    work.id,
  )
  const unclaimed = next(arms(clear.id).no.id)
  const award = next(arms(unclaimed.id).yes.id)
  check(
    chapter.clearAwards?.some((a) => a.cardId === award.id),
    'Expected an orb award at ' + award.id,
  )
  note(menu.id, {
    kind: 'select',
    key: 'cat',
    refs: [
      ...formulaRefs(talks).flatMap((t) => [prev(t.nodeId).id, t.nodeId]),
      hall.id,
      pick(spoke.id).id,
      library.id,
      prev(start.id).id,
      start.id,
      follow.id,
      argument.id,
      leave.id,
      stay.id,
      work.id,
      decline.id,
      earlier(clear.id).id,
      offer.id,
      award.id,
    ].map(ref),
  })
}

/** Each failed recap leads to the same ending. The other arm advances to
 * the next recap until the last one reaches the orb check. */
function confession(ctx: GuidanceContext) {
  const { sections, related, parents, one, pick, sibling, next, prev, ref, note, arms } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const chapter = one(
    [...sections.values()].filter((s) => s.route === 'fujibayashi'),
    'sisters',
  )
  const leave = one(
    chapter.nodes.filter(
      (n) =>
        parents.has(n.id) &&
        related(n.id).some((c) => c.endingKind === 'bad') &&
        related(sibling(n.id).id).some((c) => c.conditionRef),
    ),
    chapter.sectionId,
  )
  const bad = next(leave.id)
  const run = sibling(leave.id)
  let test = next(run.id)
  const steps: string[] = []
  while (test.conditionRef && steps.length < chapter.nodes.length) {
    const failed = one(
      related(test.id).filter((n) => next(n.id) === bad),
      test.id,
    )
    const passed = sibling(failed.id)
    steps.push(pick(passed.id).id)
    test = next(passed.id)
  }
  check(steps.length === 4 && test.conditionFormula?.kind === 'not', 'Missing ending checks at ' + test.id)
  const good = next(arms(test.id).no.id)
  check(good.endingKind === 'good', 'Missing ending at ' + test.id)
  note(prev(run.id).id, {
    kind: 'select',
    key: 'confession',
    refs: [...steps, run.id, good.id, leave.id, bad.id].map(ref),
  })
}

export function addEndingGuidance(ctx: GuidanceContext) {
  lunchSubstitution(ctx)
  walkHome(ctx)
  baseball(ctx)
  forbidden(ctx)
  hallway(ctx)
  cat(ctx)
  confession(ctx)
}
