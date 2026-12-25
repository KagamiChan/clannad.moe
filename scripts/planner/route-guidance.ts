import { parseSelectTemplate, routeIdForBadge, routeTextResolver } from '@clannad/core/node-labels'
import type { StoredSection } from '@clannad/core/node-schema'
import type { ChoiceRef, CommentSelectRef, GuidanceRule, NodeIndexEntry } from '@clannad/core/types'

type Node = StoredSection['nodes'][number]
type Row = {
  kind: GuidanceRule['kind']
  key: string
  refs: CommentSelectRef[]
  date?: string
  labels?: Record<string, string>
}

/** Compile the shared choice paths, route badges and branch owners before localization. */
export function compileRouteGuidance(
  sections: ReadonlyMap<string, StoredSection>,
  nodes: ReadonlyMap<string, { sectionId: string; node: Node }>,
  parents: ReadonlyMap<string, string>,
  check: (ok: unknown, message: string) => asserts ok,
) {
  const result = new Map<string, Row[]>()
  const get = (id: string) => nodes.get(id)!.node
  const ref = (id: string): CommentSelectRef => ({ kind: 'node', sectionId: nodes.get(id)!.sectionId, nodeId: id })
  const route = (key: string): CommentSelectRef => ({ kind: 'route', routeId: routeIdForBadge(key), effect: 'enter' })
  function date(sectionId: string) {
    const day = sectionId.match(/^public\/apr-(\d+)$/)
    check(day, 'Expected a School Life day at ' + sectionId)
    return '4/' + day[1]
  }
  function one<T>(items: T[], id: string): T {
    check(items.length === 1, 'Expected one route guidance binding at ' + id)
    return items[0]
  }
  function related(id: string, incoming = false) {
    return sections
      .get(nodes.get(id)!.sectionId)!
      .edges.filter((e) => (incoming ? e.to === id : e.from === id))
      .map((e) => get(incoming ? e.from : e.to))
  }
  const enters = (n: Node) => n.routeBadges.filter((badge) => badge.effect === 'enter').map((badge) => badge.key)
  function path(n: Node) {
    const group = one(n.comment?.optionGroups ?? [], n.id)
    return group.choices.map((c) => bind(c.choiceRef).id)
  }
  function bind(r: ChoiceRef) {
    check(nodes.get(r.nodeId)?.sectionId === r.sectionId, 'Invalid route guidance reference ' + r.nodeId)
    return get(r.nodeId)
  }
  function add(id: string, rows: Row[]) {
    check(!result.has(id) && get(id).comment && !get(id).comment?.selectId, 'Conflicting route guidance at ' + id)
    result.set(id, rows)
  }
  for (const { node: owner, sectionId } of nodes.values()) {
    const spec = owner.routeGuidance
    if (!spec) continue
    const id = owner.id
    switch (spec.kind) {
      case 'sequence': {
        const steps = path(owner)
        check(steps.length === 3 && bind(spec.ending).kind === 'quit', 'Invalid sequence at ' + id)
        const extra = steps[2]
        const extended = enters(get(extra))
        const first = enters(get(steps[0]))
        const other = one(
          first.filter((k) => !extended.includes(k) && routeIdForBadge(k) !== spec.ending.sectionId),
          id,
        )
        check(extended.length === 2, 'Invalid additional step at ' + id)
        add(id, [
          { kind: 'checklist', key: 'path', date: date(sectionId), refs: steps.slice(0, -1).map(ref) },
          {
            kind: 'outcome',
            key: 'sequence',
            refs: [route(other), ref(spec.ending.nodeId), ref(extra), ...extended.map(route)],
          },
        ])
        break
      }
      case 'encounter': {
        const choice = one(path(owner), id)
        const target = one(enters(get(choice)), choice)
        const person = 'route.' + routeIdForBadge(target) + '.title'
        const other = one(
          related(id).filter((n) => n.id !== choice && enters(n).length),
          id,
        )
        const exit = one(
          related(id).filter((n) => !enters(n).length),
          id,
        )
        const next = one(related(choice), choice)
        const finish = one(
          related(next.id).filter((n) => enters(n).includes(target)),
          next.id,
        )
        const [help, meet] = spec.requires.map(bind)
        const helper = one(
          enters(help).filter((k) => k !== target),
          help.id,
        )
        const menu = parents.get(help.id)
        check(menu, 'Expected a prerequisite menu at ' + help.id)
        const decline = one(
          related(menu).filter((n) => n.id !== help.id),
          menu,
        )
        const alt = bind(spec.alternativeMenu)
        add(alt.id, [
          {
            kind: 'case',
            key: 'alternative',
            labels: { person },
            date: date(spec.requires[0].sectionId),
            refs: [ref(menu), ref(help.id), ref(decline.id)],
          },
          { kind: 'checklist', key: 'path', date: date(spec.alternativeMenu.sectionId), refs: path(alt).map(ref) },
          {
            kind: 'outcome',
            key: 'encounterOnly',
            labels: { person },
            date: date(sectionId),
            refs: [ref(choice), ref(finish.id), route(target)],
          },
        ])
        add(id, [
          {
            kind: 'outcome',
            key: 'exclusive',
            labels: { person },
            refs: [ref(other.id), route(one(enters(other), other.id)), route(target)],
          },
          {
            kind: 'outcome',
            key: 'encounter',
            labels: {
              person,
              helper: 'route.' + routeIdForBadge(helper) + '.title',
              firstDay: 'section.' + spec.requires[0].sectionId + '.title',
              secondDay: 'section.' + spec.requires[1].sectionId + '.title',
            },
            refs: [ref(choice), ref(finish.id), ref(exit.id), ref(help.id), ref(meet.id), route(target)],
          },
        ])
        break
      }
      case 'conditionalEntry': {
        const trigger = one(
          related(id).filter((n) => enters(n).length),
          id,
        )
        const destination = route(one(enters(trigger), trigger.id))
        const via = bind(spec.via)
        const menu = parents.get(via.id)
        check(menu, 'Expected an entry choice at ' + via.id)
        const arm = one(related(menu, true), menu)
        const condition = one(related(arm.id, true), arm.id).conditionFormula
        check(condition?.kind === 'any', 'Expected route alternatives before ' + menu)
        const alternatives = condition.items.map((item) => {
          check(item.kind === 'all' || item.kind === 'any', 'Expected a route clause at ' + menu)
          const key = one(item.routes ?? [], menu)
          for (const pick of item.items) {
            check(
              pick.kind === 'picked' && one(enters(bind(pick.ref)), pick.ref.nodeId) === key,
              'Route label disagrees with the choices at ' + menu,
            )
          }
          return key
        })
        check(
          alternatives.length === 2 && alternatives[0] !== alternatives[1],
          'Expected two distinct routes at ' + menu,
        )
        const routes = alternatives.map(route)
        add(id, [
          { kind: 'require', key: 'entry', date: date(sectionId), refs: [ref(trigger.id), ...routes] },
          {
            kind: 'case',
            key: 'automatic',
            date: date(spec.via.sectionId),
            refs: [...routes, route(sections.get(sectionId)!.route), destination],
          },
          { kind: 'case', key: 'manual', refs: [...routes, ref(menu), ref(via.id), destination] },
        ])
      }
    }
  }
  return result
}

export function localizeRouteGuidance(
  rows: Row[],
  index: Readonly<Record<string, NodeIndexEntry>>,
  core: Readonly<Record<string, string>>,
  check: (ok: unknown, message: string) => asserts ok,
): GuidanceRule[] {
  const route = routeTextResolver(core)
  return rows.map(({ kind, key, refs, date, labels = {} }) => {
    const template = key === 'path' ? refs.map((_, i) => '{' + i + '}').join(' → ') : core['routeGuide.' + key]
    check(template, 'Missing routeGuide.' + key)
    const slots = new Set(Array.from(template.matchAll(/\{([^{}]+)\}/g), (m) => m[1]))
    const expected = [...refs.map((_, i) => String(i)), ...Object.keys(labels)]
    check(
      slots.size === expected.length && expected.every((slot) => slots.has(slot)),
      'Invalid placeholders in routeGuide.' + key,
    )
    let text = template
    for (const [name, id] of Object.entries(labels)) {
      check(core[id], 'Missing route guidance label ' + id)
      text = text.replaceAll('{' + name + '}', core[id])
    }
    const segments = parseSelectTemplate(text, refs, (r) =>
      r.kind === 'node' ? index[r.nodeId].text : route(r.routeId),
    )
    return { kind, date, segments }
  })
}
