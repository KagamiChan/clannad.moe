import { boundMenus } from '@clannad/core/menu-table'
import { formulaBranches, formulaRefs } from '@clannad/core/condition-formula'
import type { GuidanceContext } from './route-guidance.ts'

/** Follow the same recaps, question bindings and partner variants the reader sees.
 * A character being offered as a choice is distinct from seeing their scene. */
export function addCastGuidance(ctx: GuidanceContext) {
  const { sections, nodes, menuTable, links, one, related, ref, route, get, note } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const next = (id: string) => one(related(id), id)
  const prev = (id: string) => one(related(id, true), id)
  const section = (id: string) => sections.get(nodes.get(id)!.sectionId)!
  const arms = (id: string) => formulaBranches(section(id), id)
  const pick = (arm: string) => {
    const link = get(arm).choiceRef
    check(link, 'Missing earlier choice at ' + arm)
    return get(link.nodeId)
  }
  const earlier = (id: string) => {
    const link = get(id).conditionRef
    check(link, 'Missing earlier event at ' + id)
    return get(link.nodeId)
  }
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
  const encountered = earlier(recovery.id)
  const candidate = next(arms(recovery.id).yes.id)
  const exit = pick(prev(recovery.id).id)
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
  const inviteArm = prev(partner('yoshino').id)
  const invite = pick(inviteArm.id)
  const hall = earlier(prev(inviteArm.id).id)
  const look = prev(hall.id)
  const helpArm = prev(prev(inviteArm.id).id)
  const help = pick(helpArm.id)
  const checkHelp = prev(helpArm.id)
  const noTeam = prev(prev(checkHelp.id).id)
  const match = prev(noTeam.id)
  check(
    search.comment?.selectRefs?.some((r) => r.kind === 'node' && r.nodeId === match.id),
    'Missing match reference at ' + search.id,
  )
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
  const priorityRefs = [help.id, invite.id, noTeam.id, partner('yoshino').id, onCourt.id, partner('akio').id].map(ref)
  note(hall.id, { kind: 'summary', key: 'teamPriority', refs: priorityRefs })
  note(earlier(practiceTest.id).id, {
    kind: 'summary',
    key: 'teamPractice',
    refs: [...priorityRefs, ref(choosePractice.id), ref(visit.id)],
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
