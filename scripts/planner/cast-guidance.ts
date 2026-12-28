import { boundMenus } from '@clannad/core/menu-table'
import { formulaRefs } from '@clannad/core/condition-formula'
import type { GuidanceContext } from './route-guidance.ts'

/** Follow the same recaps, question bindings and partner variants the reader sees.
 * A character being offered as a choice is distinct from seeing their scene. */
export function addCastGuidance(ctx: GuidanceContext) {
  const { nodes, menuTable, links, one, related, ref, route, get, note, next, prev, section, arms, pick, earlier } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const groups = [...nodes.values()].flatMap(({ node }) =>
    (node.comment?.optionGroups ?? []).map((group) => ({ owner: node, group })),
  )
  const spell = links.Spell.nodeId
  const storage = links.Storage.nodeId
  const fake = links.FakeGF.nodeId
  const graduation = links.Graduation.nodeId

  // The candidate check remembers a route exit and a specific spell encounter.
  const recovery = one(
    section(fake).nodes.filter((n) => n.conditionFormula?.kind === 'observed'),
    fake,
  )
  const observed = recovery.conditionFormula
  check(
    observed?.kind === 'observed' && observed.ref.nodeId === earlier(recovery.id).id,
    'Wrong spell encounter at ' + recovery.id,
  )
  const encountered = get(observed.ref.nodeId)
  const candidate = next(arms(recovery.id).yes.id)
  const lunchArm = prev(recovery.id)
  const lunch = prev(lunchArm.id)
  const picked = lunch.conditionFormula
  check(picked?.kind === 'picked' && picked.ref.nodeId === pick(lunchArm.id).id, 'Wrong lunch choice at ' + lunch.id)
  const exit = get(picked.ref.nodeId)
  const exited = exit.routeBadges.filter((b) => b.effect === 'exit').map((b) => b.key)
  const attempt = prev(spell)
  const meet = pick(prev(encountered.id).id)
  const available = meet.routeBadges.filter((b) => b.effect === 'enter').map((b) => b.key)
  check(
    available.length === 2 && exited.length === 2 && available.every((k) => exited.includes(k)),
    'Inconsistent route eligibility at ' + meet.id,
  )

  // Both of Tomoyo's failed checks converge on the Nagisa check. The second
  // check can also succeed when its earlier question was skipped.
  const fallback = prev(prev(encountered.id).id)
  const failed = one(
    related(fallback.id, true).filter((n) => !n.includesSkipped),
    fallback.id,
  )
  const priority = next(arms(prev(failed.id).id).yes.id)
  const cast = [exit, attempt, get(spell), encountered, priority, candidate, get(fake)]
  for (const question of [prev(exit.id), prev(attempt.id)]) {
    note(question.id, {
      kind: 'summary',
      key: 'recoverCandidate',
      refs: [...cast.map((n) => ref(n.id)), ...exited.map(route)],
    })
  }

  const store = section(storage)
  const test = one(
    store.nodes.filter((n) => n.conditionRef?.nodeId === encountered.id),
    storage,
  )
  const name = prev(test.id)
  const split = arms(test.id)
  const nagisa = next(split.yes.id)
  const akio = next(split.no.id)
  const intro = one(
    groups.filter(
      ({ group }) => group.participants?.includes('nagisa') && group.choices.at(-1)?.choiceRef.nodeId === meet.id,
    ),
    meet.id,
  )
  note(intro.owner.id, {
    kind: 'outcome',
    key: 'storageSubstitute',
    refs: [storage, name.id, test.id, nagisa.id, akio.id].map(ref),
  })
  note(prev(meet.id).id, {
    kind: 'summary',
    key: 'spellPriority',
    refs: [
      ref(meet.id),
      ...available.map(route),
      ...[spell, priority.id, encountered.id, storage, nagisa.id, akio.id, fake].map(ref),
    ],
  })

  // The first check selects the cafeteria answer. Its sibling leaves
  // this route entirely. Only the second check can restore the candidate.
  const window = ctx.sibling(exit.id)
  const destinations = window.routeBadges.filter((b) => b.effect === 'enter')
  check(
    destinations.length === 2 && destinations.every((b) => exited.includes(b.key)),
    'Wrong lunch routes at ' + window.id,
  )
  const entryDay = one(
    [...nodes.values()].filter(({ node }) =>
      node.jumps.some((j) => j.kind === 'transition' && j.target.sectionId === section(fake).sectionId),
    ),
    fake,
  )
  check(
    section(entryDay.node.id).nodes.some((n) =>
      n.jumps.some((j) => j.kind === 'transition' && j.target.sectionId === links.Storage.sectionId),
    ),
    'Missing storage entry on ' + entryDay.sectionId,
  )
  const common = route(section(spell).route)
  const day = 'section.' + entryDay.sectionId + '.title'
  const icon = (id: string) => {
    const mark = get(id).eventMark
    check(mark, 'Missing event icon at ' + id)
    return 'event.' + mark + '.label'
  }
  note(spell, {
    kind: 'summary',
    key: 'spellStart',
    labels: { day: 'section.' + section(spell).sectionId + '.title', icon: icon(spell) },
    refs: [common, ref(attempt.id)],
  })
  note(storage, {
    kind: 'summary',
    key: 'storageStart',
    labels: { day, icon: icon(storage) },
    refs: [ref(spell), common],
  })
  note(fake, { kind: 'summary', key: 'fakeStart', labels: { day }, refs: [ref(spell), common] })
  note(lunch.id, {
    kind: 'summary',
    key: 'lunchRoutes',
    labels: { day },
    refs: [
      ref(prev(exit.id).id),
      ref(window.id),
      ...destinations.map((b) => route(b.key)),
      route(section(fake).route),
      ref(exit.id),
      ref(candidate.id),
      ref(spell),
      ref(encountered.id),
    ],
  })
  // The storage check accepts another answer besides the spell encounter.
  const either = test.conditionFormula
  check(
    either?.kind === 'any' &&
      either.items.length === 2 &&
      either.items.some((i) => i.kind === 'observed' && i.ref.nodeId === encountered.id),
    'Wrong spell alternatives at ' + test.id,
  )
  const extra = either.items.find((i) => i.kind === 'picked')
  check(extra, 'Missing alternative at ' + test.id)
  note(recovery.id, {
    kind: 'summary',
    key: 'spellOnly',
    labels: {
      day: 'section.' + observed.ref.sectionId + '.title',
      earlier: 'section.' + extra.ref.sectionId + '.title',
    },
    refs: [ref(spell), ref(encountered.id), route(store.route), ref(extra.ref.nodeId)],
  })

  // Follow the shared A/B gate backwards from the verified special scene.
  const twins = one(
    groups.filter(({ group }) => group.sistersScene === 'special'),
    storage,
  ).owner
  const special = menuTable.nodes[twins.id]?.availabilityTarget
  check(special, 'Missing special storage scene at ' + twins.id)
  const version = prev(prev(special).id)
  check(earlier(version.id) === twins, 'Wrong storage scene selector at ' + twins.id)
  const twinsTest = prev(prev(version.id).id)
  const standard = next(
    one(
      related(version.id).filter((n) => next(n.id).id !== special),
      version.id,
    ).id,
  )
  const substitute = next(arms(twinsTest.id).no.id)
  note(twins.id, {
    kind: 'summary',
    key: 'storageTwins',
    refs: [storage, standard.id, special, spell, earlier(twinsTest.id).id, prev(twinsTest.id).id, substitute.id].map(
      ref,
    ),
  })

  const fuko = groups.filter(({ group }) => group.participants?.includes('fuko') && group.spellScene)
  const met = one(
    fuko.filter(({ group }) => group.appearances?.includes('Spell')),
    storage,
  )
  const gate = one(
    store.nodes.filter((n) => n.conditionRef?.nodeId === met.owner.id),
    storage,
  )
  const offer = next(arms(gate.id).yes.id)
  const nomination = one(
    related(offer.id).filter((n) => next(n.id) === substitute),
    offer.id,
  )
  const opening = one(
    fuko.flatMap(({ owner }) =>
      owner.routeGuidance?.kind === 'encounter' ? [owner.routeGuidance.alternativeMenu] : [],
    ),
    offer.id,
  )
  note(opening.nodeId, { kind: 'outcome', key: 'storageFuko', refs: [storage, nomination.id, substitute.id].map(ref) })

  // The winning partners already have physical last-shot variants. The
  // selected variant determines the chart's two options in script order.
  const last = one(
    boundMenus(menuTable).filter((m) => m.role === 'live-choice' && get(m.parentId).eventMark === 'Basketball'),
    'Basketball',
  )
  const variants = last.variants ?? []
  const partner = (key: string) =>
    get(
      one(
        variants.filter((v) => v.id === key),
        last.parentId,
      ).partnerNodeId,
    )
  const active = one(
    variants.filter((v) => v.active),
    last.parentId,
  )
  const order = [...active.choices]
    .sort((a, b) => a.index - b.index)
    .map((c) => {
      const o = one(
        last.choices.filter((o) => o.index === c.index && o.serial === c.serial),
        last.parentId,
      )
      check(o.nodeId, 'Unbound last shot at ' + last.parentId)
      return o.nodeId
    })
  const canWin = prev(prev(last.parentId).id)
  const team = section(canWin.id)
  const search = one(
    team.nodes.filter((n) => n.formulaRef?.nodeId === canWin.id),
    canWin.id,
  )
  // Each first visit is the unobserved arm of its own room check.
  const building = next(search.id)
  const rooms = building.searchRooms
  check(rooms?.length === 4, 'Expected four search rooms at ' + building.id)
  const checks = rooms.map((id) => {
    const gate = prev(id)
    const f = gate.conditionFormula
    check(f?.kind === 'observed' && f.ref.nodeId === id && arms(gate.id).no.id === id, 'Wrong first visit at ' + id)
    return gate
  })
  const choices = checks.map((n) => prev(n.id))
  const questions = [...new Set(choices.map((n) => prev(n.id)))]
  const grouped = questions.flatMap((q) => {
    const pair = choices.filter((n) => prev(n.id) === q)
    check(pair.length === 2, 'Expected two locations at ' + q.id)
    return pair
  })
  note(checks[0].id, {
    kind: 'summary',
    key: 'firstRoomVisit',
    refs: [search, ...questions, ...grouped].map((n) => ref(n.id)),
  })

  // All exhausted search paths rejoin the same earlier invitation check.
  const returns = team.nodes.filter((n) =>
    n.jumps.some((j) => j.kind === 'menuReturn' && j.target.nodeId === building.id),
  )
  const recap = one([...new Set(returns.map((n) => next(n.id)))], building.id)
  const invitation = earlier(recap.id)
  const skip = ctx.skipCauses.causes[invitation.id]
  check(skip && skip.bypasses === null, 'Missing invitation gate at ' + invitation.id)
  const entrance = one(skip.expr.items, invitation.id)
  check(
    entrance.kind === 'observed' && related(recap.id).some((n) => n.includesSkipped),
    'Invalid invitation recap at ' + recap.id,
  )
  const call = earlier(entrance.parentId)
  const decline = pick(ctx.sibling(entrance.ref.nodeId).id)
  note(recap.id, {
    kind: 'summary',
    key: 'skippedInvitation',
    labels: { day: 'section.' + section(call.id).sectionId + '.title' },
    refs: [call, decline, invitation].map((n) => ref(n.id)),
  })
  const inviteArm = prev(partner('yoshino').id)
  const invite = pick(inviteArm.id)
  const hall = earlier(prev(inviteArm.id).id)
  const look = prev(hall.id)
  const helpArm = prev(prev(inviteArm.id).id)
  const help = pick(helpArm.id)
  const checkHelp = prev(helpArm.id)
  const noTeam = prev(prev(checkHelp.id).id)
  const match = prev(noTeam.id)
  // The two verified Nagisa scenes encode the April day in their last two digits.
  function aprilDay(id: string) {
    const scene = one(get(id).scriptPoints ?? [], id).scene.match(/^seen64(\d{2})\.ss$/)
    check(scene, 'Missing basketball date at ' + id)
    return Number(scene[1])
  }
  note(search.id, {
    kind: 'summary',
    key: 'teamSchedule',
    labels: { recruit: aprilDay(search.id), play: aprilDay(match.id), icon: icon(last.parentId) },
    refs: [ref(match.id)],
  })
  note(search.id, {
    kind: 'outcome',
    key: 'teamOverview',
    refs: [ref(canWin.id), ref(last.parentId), route(team.route), ref(graduation)],
  })
  note(canWin.id, {
    kind: 'summary',
    key: 'shotOrder',
    refs: [search.id, match.id, active.partnerNodeId, last.parentId, ...order].map(ref),
  })
  note(prev(look.id).id, { kind: 'summary', key: 'inviteCoach', refs: [look.id, hall.id, invite.id].map(ref) })

  const akioArm = prev(partner('akio').id)
  const practiceTest = prev(akioArm.id)
  const practice = one(
    related(practiceTest.id).filter((n) => n !== akioArm),
    practiceTest.id,
  )
  const choosePractice = pick(practice.id)
  const onCourt = next(practice.id)
  const visit = one(
    team.nodes.filter(
      (n) =>
        n.conditionFormula?.kind === 'any' &&
        formulaRefs(n.conditionFormula).some((r) => r.nodeId === choosePractice.id),
    ),
    practiceTest.id,
  )
  const passShot = one(
    related(last.parentId).filter((n) => n.kind === 'option' && related(n.id).includes(visit)),
    last.parentId,
  )
  const afterPass = arms(visit.id)
  const unclaimed = next(afterPass.yes.id)
  const good = next(arms(unclaimed.id).no.id)
  const bad = next(afterPass.no.id)
  check(good.endingKind === 'good' && bad.endingKind === 'bad', 'Missing endings at ' + visit.id)
  note(last.parentId, { kind: 'aside', key: 'afterPass', refs: [passShot.id, visit.id, good.id, bad.id].map(ref) })
  const priorityRefs = [help.id, invite.id, noTeam.id, partner('yoshino').id, onCourt.id, partner('akio').id].map(ref)
  note(hall.id, { kind: 'summary', key: 'teamPriority', refs: priorityRefs })
  note(earlier(practiceTest.id).id, {
    kind: 'summary',
    key: 'teamPractice',
    refs: [...priorityRefs, ref(choosePractice.id), ref(visit.id)],
  })

  // The graduation recap remembers the school choices. The story alternative
  // points to the full encounter condition, including the practice exclusion.
  const ceremony = section(graduation)
  const story = one(
    ceremony.nodes
      .flatMap((n) => n.comment?.optionGroups ?? [])
      .filter((g) => g.graduationGuest === 'koukoStory' && g.choices.length > 1),
    graduation,
  )
  const alternative = one(story.eventRoles?.filter((r) => r.event === 'Graduation') ?? [], graduation)
  check(alternative.role === 'alternative', 'Missing school encounter at ' + graduation)
  const encounter = alternative.bypass.nodeId
  const schoolChoices = groups
    .filter(({ group }) => group.graduationGuest === 'koukoSchool')
    .map(({ group }) => one(group.choices, graduation).choiceRef.nodeId)
  const school = one(
    ceremony.nodes.filter(
      ({ conditionFormula: f }) =>
        f?.kind === 'any' &&
        f.items.length === schoolChoices.length &&
        schoolChoices.every((id) =>
          f.items.some((item) => item.kind === 'observed' && get(item.ref.nodeId).choiceRef?.nodeId === id),
        ),
    ),
    graduation,
  )
  note(school.id, {
    kind: 'summary',
    key: 'schoolEncounter',
    refs: [ref(encounter), route(section(encounter).route)],
  })

  const guestPath = (key: 'tomoyo' | 'misae') =>
    one(
      groups.filter(
        ({ group }) =>
          group.graduationGuest === key && group.choices.at(-1)?.choiceRef.nodeId === prev(partner(key).id).id,
      ),
      graduation,
    )
  const tomoyo = guestPath('tomoyo')
  const recruited = one(
    section(graduation).nodes.filter((n) => n.conditionRef?.nodeId === partner('tomoyo').id),
    graduation,
  )
  note(tomoyo.owner.id, {
    kind: 'summary',
    key: 'tomoyoGuest',
    refs: [pick(prev(recruited.id).id).id, partner('tomoyo').id, graduation].map(ref),
  })
  const misae = guestPath('misae')
  const accept = prev(partner('misae').id)
  const asked = prev(accept.id)
  const pass = prev(prev(prev(asked.id).id).id)
  check(
    misae.group.choices.length === 2 && misae.group.choices[0].choiceRef.nodeId === pass.id,
    'Missing decision before inviting Misae at ' + misae.owner.id,
  )
  const talked = pick(prev(asked.id).id)
  note(misae.owner.id, {
    kind: 'summary',
    key: 'misaeGuest',
    refs: [prev(talked.id).id, talked.id, pass.id, asked.id, accept.id, graduation].map(ref),
  })
}
