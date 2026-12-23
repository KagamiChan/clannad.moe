import Clannad.Verify.Graph
import Clannad.Verify.Task

namespace Clannad.Verify

def matchesCard (c : Catalog) (id : String) (s : State) (a : Action) (m : Choices) :=
  (sitesFor c id).any (·.matches s a m)

/-- Both arms use the same external inputs after the intervention. A successful
positive arm executes a target action. A negative arm must reach title and
exclude every target on every transition, including the last one. A pending
condition is discharged only by a matching transition, never by an empty
set of sites or by the parent choice itself. -/
inductive BadgeRun (p : Program) (sites : Array CardSite) (tape : InputTape) (want : Bool) :
    Option (Array CardSite) → VisitCounts → State → Choices → Prop where
  | title {counts : VisitCounts} {s : State} {m : Choices} :
      want = false → s.cursor = none → BadgeRun p sites tape want none counts s m
  | hit {pos : Cursor} {counts : VisitCounts} {a : Action} {next : VisitCounts} {s t : State}
      {m : Choices} :
      want = true → s.cursor = some pos → inputAt p tape counts pos = some (a,next) →
      transition p s a = some t → sites.any (·.matches s a m) = true →
      BadgeRun p sites tape want none counts s m
  | step {pending : Option (Array CardSite)} {pos : Cursor} {counts : VisitCounts} {a : Action}
      {next : VisitCounts} {s t : State} {m : Choices} :
      s.cursor = some pos → inputAt p tape counts pos = some (a,next) →
      transition p s a = some t → sites.any (·.matches s a m) = false →
      BadgeRun p sites tape want (pending.filter fun cards => !cards.any (·.matches s a m))
        next t (recordChoice p m s a) →
      BadgeRun p sites tape want pending counts s m

/-- Accumulate the proof in an erased continuation to keep long VM runs tail recursive. -/
private def runArm {goal : Prop} (p : Program) (sites : Array CardSite) (tape : InputTape) (want : Bool) :
    Nat → (pending : Option (Array CardSite)) → (counts : VisitCounts) → (s : State) → (m : Choices) →
      (BadgeRun p sites tape want pending counts s m → goal) → Option (PLift goal)
  | 0,_,_,_,_,_ => none
  | fuel+1,pending,counts,s,m,finish =>
    match cur : s.cursor with
    | none =>
      match pending with
      | none => if h : want = false then some ⟨finish (.title h cur)⟩ else none
      | some _ => none
    | some pos =>
      match inp : inputAt p tape counts pos with
      | none => none
      | some (a,next) =>
        match tr : transition p s a with
        | none => none
        | some t =>
          match hit : sites.any (·.matches s a m) with
          | true =>
            match pending with
            | none => if h : want = true then some ⟨finish (.hit h cur inp tr hit)⟩ else none
            | some _ => none
          | false => runArm p sites tape want fuel
              (pending.filter fun cards => !cards.any (·.matches s a m)) next t (recordChoice p m s a)
              (fun rest => finish (.step cur inp tr hit rest))

def suffixTape (p : Program) (start : State) (actions : List Action) :
    Option InputTape := Id.run do
  let mut tape : InputTape := {}
  let mut s := start
  for a in actions do
    let some pos := s.cursor | return none
    if a matches .choose _ | .answer _ then
      tape := tape.insert pos ((tape[pos]?.getD #[]).push a)
    let some t := transition p s a | return none
    s := t
  return some tape

/-- Fill only missing visits. Always choosing zero at a newly encountered
menu can loop forever (e.g. basketball recruitment). This is a candidate
generator only: both arms are checked again against the same completed tape. -/
def completeTape (p : Program) (start : State) (recorded : InputTape) : InputTape := Id.run do
  let mut tape := recorded
  let mut counts : VisitCounts := {}
  let mut s := start
  for _ in [:100000] do
    let some pos := s.cursor | break
    if let some (.menu _ opts) := (p.fetch pos).map Instr.op then
      let entries := tape[pos]?.getD #[]
      let n := counts[pos]?.getD 0
      if n == entries.size then tape := tape.insert pos (entries.push (.choose (n % opts.size)))
    let some (a,next) := inputAt p tape counts pos | break
    let some t := transition p s a | break
    counts := next
    s := t
  return tape

def targetSites (c : Catalog) (targets : Array String) := targets.flatMap (sitesFor c)

private def requiredVisit (c : Catalog) (badge opt : String) : Option (Array CardSite) :=
  if badge == opt then none else some (sitesFor c badge)

def BadgeExit (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m good bad rest left right tape,
    withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
    Reachable p {names := cert.names} s ∧ cert.actions = .choose good :: rest ∧
    good ≠ bad ∧ matchesCard c opt s (.choose bad) m = true ∧
    (targetSites c targets).any (·.matches s (.choose bad) m) = false ∧
    transition p s (.choose good) = some left ∧ transition p s (.choose bad) = some right ∧
    (suffixTape p left rest).map (completeTape p right) = some tape ∧
    BadgeRun p (targetSites c targets) tape true none {} left (recordChoice p m s (.choose good)) ∧
    BadgeRun p (targetSites c targets) tape false (requiredVisit c badge opt) {} right (recordChoice p m s (.choose bad))

private def exitProof (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (cert : Certificate) : Option (PLift (BadgeExit p c badge opt targets cert)) := do
  if hp : validProfile p cert.names then
    if he : Epoch.sameRun.permits cert.actions then
      match hist : withHistory p {names := cert.names} {} cert.history, acts : cert.actions with
      | some (s,m), .choose good :: rest =>
        for site in sitesFor c opt do
          let some (.choose bad) := site.site.action | continue
          if diff : good ≠ bad then
            if hit : matchesCard c opt s (.choose bad) m then
              match l : transition p s (.choose good), r : transition p s (.choose bad) with
              | some left, some right =>
                match ht : (suffixTape p left rest).map (completeTape p right) with
                | some tape =>
                  let sites := targetSites c targets
                  if clear : sites.any (·.matches s (.choose bad) m) = false then
                    let some yes := runArm p sites tape true 100000 none {} left
                      (recordChoice p m s (.choose good)) id | continue
                    let some no := runArm p sites tape false 100000 (requiredVisit c badge opt) {} right
                      (recordChoice p m s (.choose bad)) id | continue
                    return ⟨hp,he,s,m,good,bad,rest,left,right,tape,hist,
                      replay_sound (withHistory_replay hist),acts,diff,hit,clear,l,r,ht,yes.down,no.down⟩
                | none => continue
              | _,_ => continue
        none
      | _,_ => none
    else none
  else none

def checkBadgeExit (p : Program) (c : Catalog) (badge opt : String) (sources targets : Array String)
    (cert : Certificate) :=
  (exitProof p c badge opt targets cert).isSome &&
    sources.any fun src => targets.any fun dst => checkEndpoints p c src dst cert

/-- Cached-prefix variant of `checkBadgeExit` when `start` is already the
result of `withHistory` on the certificate's history prefix. -/
def checkBadgeExitFrom (p : Program) (c : Catalog) (badge opt : String)
    (sources targets : Array String) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions do return false
  unless sources.any fun src => targets.any fun dst =>
      checkEndpointsFrom p c src dst names start.state start.choices actions target do
    return false
  let .choose good :: rest := actions | return false
  let s := start.state
  let m := start.choices
  let sites := targetSites c targets
  for site in sitesFor c opt do
    let some (.choose bad) := site.site.action | continue
    unless good != bad do continue
    unless matchesCard c opt s (.choose bad) m do continue
    let some left := transition p s (.choose good) | continue
    let some right := transition p s (.choose bad) | continue
    let some tape := (suffixTape p left rest).map (completeTape p right) | continue
    if sites.any (·.matches s (.choose bad) m) then continue
    if (runArm p sites tape true 100000 none {} left
        (recordChoice p m s (.choose good)) id).isNone then continue
    if (runArm p sites tape false 100000 (requiredVisit c badge opt) {} right
        (recordChoice p m s (.choose bad)) id).isNone then continue
    return true
  return false

theorem checkBadgeExit_sound {p : Program} {c : Catalog} {badge opt : String}
    {sources targets : Array String} {cert : Certificate}
    (h : checkBadgeExit p c badge opt sources targets cert = true) :
    BadgeExit p c badge opt targets cert ∧
    (sources.any fun src => targets.any fun dst => checkEndpoints p c src dst cert) = true :=
  ⟨((exitProof p c badge opt targets cert).get (Bool.and_eq_true_iff.mp h).1).down,
    (Bool.and_eq_true_iff.mp h).2⟩

def SameRun (p : Program) (s t : State) : Prop :=
  ∃ actions, Epoch.sameRun.permits actions = true ∧ replay p s actions = some t

def BadgeEnter (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ dst ∈ targets, checkEndpoints p c src dst cert = true ∧
    ∃ s m t n a z, Reachable p {names := cert.names} s ∧
      withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      cert.actions.head? = some a ∧ matchesCard c src s a m = true ∧
      SameRun p s t ∧ withHistory p s m cert.actions.dropLast = some (t,n) ∧
      cert.actions.getLast? = some z ∧ matchesCard c dst t z n = true

private def enterProof (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) : Option (PLift (BadgeEnter p c src targets cert)) := do
  if hp : validProfile p cert.names then
    if he : Epoch.sameRun.permits cert.actions then
      if hs : Epoch.sameRun.permits cert.actions.dropLast then
        match hist : withHistory p {names := cert.names} {} cert.history,
            first : cert.actions.head?, last : cert.actions.getLast? with
        | some (s,m), some a, some z =>
          if ha : matchesCard c src s a m then
            match path : withHistory p s m cert.actions.dropLast with
            | some (t,n) =>
              for dst in targets.attach do
                if hz : matchesCard c dst.val t z n then
                  if ok : checkEndpoints p c src dst.val cert then
                    return ⟨hp,he,dst.val,dst.property,ok,s,m,t,n,a,z,
                      replay_sound (withHistory_replay hist),hist,first,ha,
                      ⟨_,hs,withHistory_replay path⟩,path,last,hz⟩
              none
            | none => none
          else none
        | _,_,_ => none
      else none
    else none
  else none

def checkBadgeEnter (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) := (enterProof p c src targets cert).isSome

/-- Cached-prefix variant of `checkBadgeEnter` when `start` is already the
result of `withHistory` on the certificate's history prefix. -/
def checkBadgeEnterFrom (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions &&
      Epoch.sameRun.permits actions.dropLast do return false
  let some a := actions.head? | return false
  let some z := actions.getLast? | return false
  unless matchesCard c src start.state a start.choices do return false
  let some (t,n) := withHistory p start.state start.choices actions.dropLast | return false
  return targets.any fun dst =>
    matchesCard c dst t z n &&
      checkEndpointsFrom p c src dst names start.state start.choices actions target

theorem checkBadgeEnter_sound {p : Program} {c : Catalog} {src : String} {targets : Array String}
    {cert : Certificate} (h : checkBadgeEnter p c src targets cert = true) :
    BadgeEnter p c src targets cert :=
  ((enterProof p c src targets cert).get h).down

def BadgeClaim.key (q : BadgeClaim) := s!"{q.id}:{q.badge.effect}:{q.badge.key}"

def badgeTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for q in badgeClaims ch do
    let targets := routeTargets q.badge.key
    let pairs := q.sources.flatMap fun src => targets.map (src,·)
    let plans := pairs.toList.flatMap fun (src,dst) => (objectives c [src,dst]).toOption.getD []
    if plans.isEmpty then continue
    let hits := fun (db : Corpus) => pairs.flatMap fun pair => db.jumps[pair]?.getD #[]
    let accepts := if q.badge.effect == "enter" then checkBadgeEnter p c q.id targets
      else checkBadgeExit p c q.id q.optionId q.sources targets
    let acceptsFrom := if q.badge.effect == "enter" then checkBadgeEnterFrom p c q.id targets
      else checkBadgeExitFrom p c q.id q.optionId q.sources targets
    work := work.push {
      key := ("badge",q.key)
      plans, accepts
      acceptsFrom := some acceptsFrom
      indexed := some hits
      covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
      titleStateOnly := !(#[q.id, q.optionId] ++ q.sources ++ targets).any (fun id =>
        (sitesFor c id).any (·.fromSave)) }
  return work

def badgeFindings (ch : Guide.Section) (proved : Proved) : Array Finding := Id.run do
  let mut rows := #[]
  let claims := badgeClaims ch
  for q in claims do
    let b := q.badge
    let error := fun msg => finding "badge" q.key "ERROR" msg none
    if (routeTargets b.key).isEmpty then
      rows := rows.push (error "unknown route key")
    else if (claims.filter fun x => x.id == q.id && x.badge.key == b.key).size > 1 then
      rows := rows.push (error "duplicate or contradictory route badges")
    else
      let steps := (proved[("badge",q.key)]?).map (·.stop)
      rows := rows.push (result "badge" q.key (steps.elim (.error "no checked route witness") .ok))
  for n in ch.nodes do
    unless n.kind == "selection" do continue
    let children := ch.nodes.filter fun child => child.kind == "option" &&
      ch.edges.any (fun e => e.fromId == n.id && e.to == child.id)
    if children.size < 2 then continue
    for child in children do
      for b in child.routeBadges do
        if b.effect == "exit" && !children.any (fun other => other.id != child.id &&
            other.routeBadges.any (fun x => x.key == b.key && x.effect == "enter")) then
          rows := rows.push (finding "badge" s!"{n.id}:missing-enter:{b.key}" "ERROR"
            "route exit requires a matching enter badge on a sibling" none)
    for b in children[0]!.routeBadges do
      if (b.effect == "enter" || b.effect == "exit") && children.all (fun child =>
          child.routeBadges.any (fun x => x.effect == b.effect && x.key == b.key)) then
        rows := rows.push (finding "badge" s!"{n.id}:{b.effect}:{b.key}" "ERROR"
          "every option carries the same route badge" none)
  return rows

end Clannad.Verify
