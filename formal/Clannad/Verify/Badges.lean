import Clannad.Persistent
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

/-- Stop at the next input so a later answer cannot supply the claimed
effect. Failure or fuel exhaustion gives no evidence for either polarity. -/
private def observeEffect (p : Program) (effect : EventEffect) (start : State)
    (answer : Nat) : Option Bool := do
  let mut s ← transition p start (.choose answer)
  for _ in [:100000] do
    let some pos := s.cursor | return false
    let instr ← p.fetch pos
    match effect with
    | .increment n =>
      if s.regs.read ⟨.f,n⟩ == start.regs.read ⟨.f,n⟩ + 1 then return true
    | .visit scene line =>
      if pos.scene == scene && instr.line == line then return true
    if instr.op matches .menu .. | .dialog _ then return false
    s ← transition p s .advance
  none

/-- Change only the current answer. The selected branch must produce
the event-specific outcome and a sibling must produce the opposite. -/
private def contributes (p : Program) (targets : Array String) (s : State) (a : Action) : Bool := Id.run do
  let .choose i := a | return false
  let some pos := s.cursor | return false
  let some ⟨line, .menu _ opts⟩ := p.fetch pos | return false
  let some (effect, want) := eventEffect targets pos.scene line i | return false
  unless observeEffect p effect s i == some want do return false
  return (List.range opts.size).any fun j =>
    j != i && observeEffect p effect s j == some (!want)

/-- Ordered replay with a local obligation at each matched step. Graduation
uses this for guest cards after separately checking inherited choices. -/
inductive OptionGroupRun (p : Program) (c : Catalog) (targets : Array String)
    (effect : State → Action → Bool) :
    List String → State → Choices → List Action → State → Prop where
  | hit {dst : String} {s t u : State} {m : Choices} {a : Action} {rest : List Action} :
      dst ∈ targets →
      matchesCard c dst s a m = true →
      transition p s a = some t →
      replay p t rest = some u →
      OptionGroupRun p c targets effect [] s m (a :: rest) u
  | matchChoice {cid : String} {cids : List String} {s t u : State} {m : Choices}
      {a : Action} {rest : List Action} :
      (matchesCard c cid s a m && effect s a) = true →
      transition p s a = some t →
      OptionGroupRun p c targets effect cids t (recordChoice p m s a) rest u →
      OptionGroupRun p c targets effect (cid :: cids) s m (a :: rest) u
  | skip {pending : List String} {s t u : State} {m : Choices}
      {a : Action} {rest : List Action} :
      transition p s a = some t →
      OptionGroupRun p c targets effect pending t (recordChoice p m s a) rest u →
      OptionGroupRun p c targets effect pending s m (a :: rest) u

/-- Every claimed answer changes an event prerequisite relative to a
sibling in the same VM state, and the run reaches an event milestone. -/
def OptionGroupContribution (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (targets : Array String) (cert : Certificate) : Prop :=
  validGroupStyles choices = true ∧
  validProfile p cert.names = true ∧
  Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m,
    Reachable p {names := cert.names} s ∧
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    OptionGroupRun p c targets (contributes p targets)
      (choices.toList.map (·.choiceRef.nodeId)) s m cert.actions cert.target

def checkOptionGroupRun (p : Program) (c : Catalog) (targets : Array String)
    (effect : State → Action → Bool) :
    List String → State → Choices → List Action → State → Bool
  | _, _, _, [], _ => false
  | [], s, m, a :: rest, u =>
    match transition p s a with
    | none => false
    | some t =>
      if targets.any (fun dst => matchesCard c dst s a m) && replay p t rest == some u then
        true
      else
        checkOptionGroupRun p c targets effect [] t (recordChoice p m s a) rest u
  | cid :: cids, s, m, a :: rest, u =>
    match transition p s a with
    | none => false
    | some t =>
      let nextPending := if (matchesCard c cid s a m && effect s a) then cids else cid :: cids
      checkOptionGroupRun p c targets effect nextPending t (recordChoice p m s a) rest u

theorem checkOptionGroupRun_sound {p : Program} {c : Catalog} {targets : Array String}
    {effect : State → Action → Bool} {pending : List String} {s u : State}
    {m : Choices} {actions : List Action}
    (h : checkOptionGroupRun p c targets effect pending s m actions u = true) :
    OptionGroupRun p c targets effect pending s m actions u := by
  induction actions generalizing pending s m with
  | nil => simp [checkOptionGroupRun] at h
  | cons a rest ih =>
    cases pending with
    | nil =>
      simp only [checkOptionGroupRun] at h
      cases tr : transition p s a with
      | none => simp [tr] at h
      | some t =>
        simp only [tr] at h
        split at h
        · rename_i hcond
          rw [Bool.and_eq_true, Array.any_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨i, hi, hmatch⟩, hrep⟩ := hcond
          exact .hit (Array.getElem_mem hi) hmatch tr hrep
        · exact .skip tr (ih h)
    | cons cid cids =>
      simp only [checkOptionGroupRun] at h
      cases tr : transition p s a with
      | none => simp [tr] at h
      | some t =>
        simp only [tr] at h
        by_cases hm : (matchesCard c cid s a m && effect s a) = true
        · simp only [hm, ↓reduceIte] at h
          exact .matchChoice hm tr (ih h)
        · have hmf : (matchesCard c cid s a m && effect s a) = false := Bool.eq_false_iff.mpr hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h
          exact .skip tr (ih h)

def checkOptionGroup (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (targets : Array String) (cert : Certificate) : Bool :=
  validGroupStyles choices &&
  validProfile p cert.names &&
  Epoch.sameRun.permits cert.actions &&
  match withHistory p {names := cert.names} {} cert.history with
  | none => false
  | some (s, m) =>
    checkOptionGroupRun p c targets (contributes p targets)
      (choices.toList.map (·.choiceRef.nodeId)) s m cert.actions cert.target

/-- Cached-prefix variant of `checkOptionGroup` when `start` is already the
result of `withHistory` on the certificate's history prefix. -/
def checkOptionGroupFrom (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (targets : Array String) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (target : State) : Bool :=
  validGroupStyles choices &&
  validProfile p names &&
  Epoch.sameRun.permits actions &&
  checkOptionGroupRun p c targets (contributes p targets)
    (choices.toList.map (·.choiceRef.nodeId)) start.state start.choices actions target

theorem checkOptionGroup_sound {p : Program} {c : Catalog} {choices : Array Guide.GroupChoice}
    {targets : Array String} {cert : Certificate}
    (h : checkOptionGroup p c choices targets cert = true) :
    OptionGroupContribution p c choices targets cert := by
  simp only [checkOptionGroup, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hstyle, hprof⟩, hepoch⟩, hrun⟩ := h
  cases hist : withHistory p {names := cert.names} {} cert.history with
  | none => simp [hist] at hrun
  | some sm =>
    simp only [hist] at hrun
    exact ⟨hstyle, hprof, hepoch, sm.1, sm.2,
      replay_sound (withHistory_replay hist), hist, checkOptionGroupRun_sound hrun⟩

/-- Exact completion sites for necessity (`required` / `requiredIfVisited`) and bypass
(`alternative`) verification. For `"64HIT"`, use `tomoyo_0520`'s `persistentPoints`
(`seen2511.ss:1081`, reached only when `64 <= F[1123]`) rather than its scene-entry `scriptPoints`. -/
def necessitySites (p : Program) (c : Catalog) (evName : String) : Array CardSite :=
  if evName == "64HIT" then
    (writeOnlySites p c "tomoyo_0520").map fun o => { id := "tomoyo_0520", site := o }
  else
    targetSites c (necessityTargets evName)

/-- Step deterministically from `start` without further player input to test whether
a write-only completion site (such as `tomoyo_0520`'s 64-hit flag write) is reached. -/
private def reachesWriteSites (p : Program) (sites : Array Observation) (start : State) : Bool := Id.run do
  if sites.isEmpty then return false
  let mut s := start
  for _ in [:100000] do
    let some pos := s.cursor | return false
    if sites.any (fun o => o.matches s .advance) then return true
    let some instr := p.fetch pos | return false
    if instr.op matches .menu .. | .dialog _ then return false
    let some next := transition p s .advance | return false
    s := next
  return false

/-- Single-witness sibling-substitution (omission) evidence: along a reachable history
`cert.history`, choosing `good` reaches `sites` while substituting a sibling `bad ≠ good`
under the same completed suffix tape prevents reaching `sites`. This is witness-backed
omission evidence for one reachable history, not a universal proof over all histories. -/
def OptionGroupOmission (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (sites : Array CardSite) (cert : Certificate) : Prop :=
  validGroupStyles choices = true ∧
  validProfile p cert.names = true ∧
  Epoch.sameRun.permits cert.actions = true ∧
  ∃ first s m good bad rest left right tape,
    choices[0]? = some first ∧
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    Reachable p {names := cert.names} s ∧
    cert.actions = .choose good :: rest ∧
    matchesCard c first.choiceRef.nodeId s (.choose good) m = true ∧
    good ≠ bad ∧
    transition p s (.choose good) = some left ∧
    transition p s (.choose bad) = some right ∧
    (suffixTape p left rest).map (completeTape p right) = some tape ∧
    BadgeRun p sites tape true none {} left (recordChoice p m s (.choose good)) ∧
    BadgeRun p sites tape false none {} right (recordChoice p m s (.choose bad))

private def omissionProof (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (sites : Array CardSite) (cert : Certificate) :
    Option (PLift (OptionGroupOmission p c choices sites cert)) := do
  if hstyle : validGroupStyles choices then
    if hp : validProfile p cert.names then
      if he : Epoch.sameRun.permits cert.actions then
        match hf : choices[0]?, hist : withHistory p {names := cert.names} {} cert.history,
            acts : cert.actions with
        | some first, some (s, m), .choose good :: rest =>
          if hmatch : matchesCard c first.choiceRef.nodeId s (.choose good) m then
            let some pos := s.cursor | none
            let some ⟨_, .menu _ opts⟩ := p.fetch pos | none
            for bad in List.range opts.size do
              if diff : good ≠ bad then
                match l : transition p s (.choose good), r : transition p s (.choose bad) with
                | some left, some right =>
                  match ht : (suffixTape p left rest).map (completeTape p right) with
                  | some tape =>
                    let some yes := runArm p sites tape true 100000 none {} left
                      (recordChoice p m s (.choose good)) id | continue
                    let some no := runArm p sites tape false 100000 none {} right
                      (recordChoice p m s (.choose bad)) id | continue
                    return ⟨hstyle, hp, he, first, s, m, good, bad, rest, left, right, tape,
                      hf, hist, replay_sound (withHistory_replay hist), acts, hmatch, diff,
                      l, r, ht, yes.down, no.down⟩
                  | none => continue
                | _, _ => continue
            none
          else none
        | _, _, _ => none
      else none
    else none
  else none

def checkOptionGroupOmission (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (sites : Array CardSite) (cert : Certificate) : Bool :=
  (omissionProof p c choices sites cert).isSome

def checkOptionGroupOmissionFrom (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (sites : Array CardSite) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (_target : State) : Bool := Id.run do
  unless validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions do
    return false
  let some first := choices[0]? | return false
  let .choose good :: rest := actions | return false
  let s := start.state
  let m := start.choices
  unless matchesCard c first.choiceRef.nodeId s (.choose good) m do return false
  let some pos := s.cursor | return false
  let some ⟨_, .menu _ opts⟩ := p.fetch pos | return false
  for bad in List.range opts.size do
    unless good != bad do continue
    let some left := transition p s (.choose good) | continue
    let some right := transition p s (.choose bad) | continue
    let some tape := (suffixTape p left rest).map (completeTape p right) | continue
    if (runArm p sites tape true 100000 none {} left
        (recordChoice p m s (.choose good)) id).isNone then continue
    if (runArm p sites tape false 100000 none {} right
        (recordChoice p m s (.choose bad)) id).isNone then continue
    return true
  return false

theorem checkOptionGroupOmission_sound {p : Program} {c : Catalog}
    {choices : Array Guide.GroupChoice} {sites : Array CardSite} {cert : Certificate}
    (h : checkOptionGroupOmission p c choices sites cert = true) :
    OptionGroupOmission p c choices sites cert :=
  ((omissionProof p c choices sites cert).get h).down

def OptionGroupClaim.eventKey (claim : OptionGroupClaim) (evName : String) : String :=
  s!"{claim.nodeId}/{claim.groupIndex}:{evName}"

/-- The first answer belongs to the claimed menu. Ordered replay checks
the remaining answers, which may belong to later menus in the section. -/
private def ownsChoices (c : Catalog) (claim : OptionGroupClaim) : Bool := Id.run do
  let some sectionId := c.sectionsByNode[claim.nodeId]? | return false
  let some first := claim.group.choices[0]? | return false
  return c.menuPairs.contains (claim.nodeId, first.choiceRef.nodeId) &&
    claim.group.choices.all fun choice =>
      choice.choiceRef.sectionId == sectionId &&
      c.sectionsByNode[choice.choiceRef.nodeId]? == some sectionId

/-- Menu visits are newest first. Consume the sequence backwards, using
the actual state of each visit, including earlier answers on repeated menus. -/
private def graduationChoices (c : Catalog) (choices : Array Guide.GroupChoice)
    (visits : MenuVisits) : Bool := Id.run do
  let mut pending := choices.toList.reverse
  let mut history := visits
  for (s,i) in visits do
    history := history.tail
    let choice :: rest := pending | break
    if matchesCard c choice.choiceRef.nodeId s (.choose i) {current := history} then
      pending := rest
  return pending.isEmpty

private def choiceVisited (c : Catalog) (cardId : String) (visits : MenuVisits) : Bool := Id.run do
  let mut history := visits
  for (s, i) in visits do
    history := history.tail
    if matchesCard c cardId s (.choose i) {current := history} then
      return true
  return false

private def menuVisited (c : Catalog) (choices : Array Guide.GroupChoice)
    (visits : MenuVisits) : Bool :=
  match choices[0]? with
  | none => false
  | some first =>
    let cursors := (sitesFor c first.choiceRef.nodeId).map (·.site.cursor)
    visits.any fun (s, _) => s.cursor.any cursors.contains

private def tapeFromVisits (vs : MenuVisits) : InputTape := Id.run do
  let mut tape : InputTape := {}
  for (s, i) in vs.reverse do
    if let some pos := s.cursor then
      tape := tape.insert pos ((tape[pos]?.getD #[]).push (.choose i))
  return tape

private def mergeAnswerInputs (tape : InputTape) (inputs : List (Cursor × Action)) : InputTape := Id.run do
  let mut out := tape
  for (pos, a) in inputs.reverse do
    if a matches .answer _ then
      out := out.insert pos ((out[pos]?.getD #[]).push a)
  return out

private def runToGraduationStart (p : Program) (c : Catalog) (tape : InputTape) (sInit : State) :
    Option State := Id.run do
  let fullTape := completeTape p sInit tape
  let mut counts : VisitCounts := {}
  let mut s := sInit
  for _ in [:100000] do
    let some pos := s.cursor | return none
    if matchesCard c graduationStart s .advance {} then return some s
    let some (a, next) := inputAt p fullTape counts pos | return none
    let some t := transition p s a | return none
    counts := next
    s := t
  return none

private def runSchoolToTransferTitleWithTrace (p : Program) (tape : InputTape) (sInit : State) :
    Option State × Array (Cursor × Nat × Nat × Nat × Bool) := Id.run do
  let fullTape := completeTape p sInit tape
  let mut counts : VisitCounts := {}
  let mut s := sInit
  let mut transferred := false
  let mut menus : Array (Cursor × Nat × Nat × Nat × Bool) := #[]
  for _ in [:100000] do
    match s.cursor with
    | none => return (if transferred then some s else none, menus)
    | some pos =>
      if schoolTransfer p pos true then transferred := true
      if let some (.menu _ opts) := (p.fetch pos).map Instr.op then
        let n := counts[pos]?.getD 0
        let recLen := (tape[pos]?.getD #[]).size
        let chosen := match (fullTape[pos]?.getD #[])[n]? with
          | some (.choose i) => i
          | _ => 0
        menus := menus.push (pos, n, chosen, opts.size, n >= recLen)
      let some (a, next) := inputAt p fullTape counts pos | return (none, menus)
      let some t := transition p s a | return (none, menus)
      counts := next
      s := t
  return (none, menus)

private def overrideTapeAt (tape : InputTape) (pos : Cursor) (visitIdx alt optCount : Nat) :
    InputTape := Id.run do
  let mut entries := tape[pos]?.getD #[]
  if visitIdx < entries.size then
    entries := entries.set! visitIdx (.choose alt)
  else
    while entries.size < visitIdx do
      entries := entries.push (.choose (entries.size % optCount))
    entries := entries.push (.choose alt)
  return tape.insert pos entries

private def runSchoolToTransferTitle (p : Program) (tape : InputTape) (sInit : State) :
    Option State × Array (Cursor × Nat × Nat × Nat × Bool) := Id.run do
  let (first, menus) := runSchoolToTransferTitleWithTrace p tape sInit
  if let some s := first then return (some s, menus)
  -- If an unrecorded menu encountered only on the counterfactual branch halted
  -- before school transfer (e.g. a branch-specific pass/shoot menu), retry by
  -- overriding the last unrecorded menu while keeping all recorded choices fixed.
  let unrecorded := menus.filter (·.2.2.2.2)
  for (pos, visitIdx, chosen, optCount, _) in unrecorded.reverse.take 3 do
    for alt in List.range optCount do
      if alt == chosen then continue
      let altTape := overrideTapeAt tape pos visitIdx alt optCount
      let (res, _) := runSchoolToTransferTitleWithTrace p altTape sInit
      if let some s := res then return (some s, menus)
  return (none, menus)

/-- Counterfactual guest-attribution check: flipping a claimed choice in the group to a sibling
answer (while keeping the rest of the run's input tape fixed) must complete a counterfactual replay
to `graduationStart` and break the declared guest's attendance flags (and, when `requireCardMiss`
is set, also prevent reaching `graduationCard guest`). Incomplete/failed counterfactual replays
(e.g., route-ending choices, replay failures, or fuel exhaustion) are never accepted as attribution
evidence. If the original school-life tape fails to reach school transfer because a downstream
recorded menu relied on the removed choice (e.g. recruiting a removed teammate), we may repair one
downstream menu only if BOTH the original (`good`) and counterfactual (`bad`) arms complete to
`graduationStart` under the same repaired tape with opposite guest-flag outcomes. We test from the
terminal choice backwards so loop-return recruitment menus (such as `nagisa_0300`) flip the decisive
confirmation choice. This rejects unrelated choices that merely coexist with the declared guest's
flags. -/
private def graduationChoiceAffectsGuest (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationGuest) (start : EdgeStart) (requireCardMiss : Bool := false) : Bool := Id.run do
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let visits := if story then start.choices.current else start.choices.loaded.getD []
  let storyTape := mergeAnswerInputs (tapeFromVisits start.choices.current) start.inputs
  let cardSites := sitesFor c (graduationCard guest)
  let posFlags := (graduationFlags guest).filter (·.2 != 0)
  let posFlagsMatch := fun (st : State) =>
    posFlags.all (fun (n, v) => st.regs.read ⟨.f, n⟩ == v)
  let checkAltGrad := fun (altGrad : State) =>
    !posFlagsMatch altGrad &&
    (!requireCardMiss ||
      (runArm p cardSites (completeTape p altGrad {}) false 100000 none {} altGrad {} id).isSome)
  let runSchoolToGrad := fun (tape : InputTape) (sInit : State) =>
    match (runSchoolToTransferTitle p tape sInit).1 with
    | none => none
    | some titleState =>
      match transition p titleState (.enter 1) with
      | none => none
      | some afterInit => runToGraduationStart p c storyTape afterInit
  for targetChoice in claim.group.choices.reverse do
    let mut afterVisits : MenuVisits := []
    let mut found : Option (State × Nat) := none
    let mut history := visits
    for (s, i) in visits do
      history := history.tail
      if matchesCard c targetChoice.choiceRef.nodeId s (.choose i) {current := history} then
        found := some (s, i)
        break
      afterVisits := (s, i) :: afterVisits
    let some (s0, good) := found | continue
    let some pos0 := s0.cursor | continue
    let some ⟨_, .menu _ opts⟩ := p.fetch pos0 | continue
    let afterTape := tapeFromVisits afterVisits.reverse
    let afterStoryTape := if story then mergeAnswerInputs afterTape start.inputs else storyTape
    let left? := transition p s0 (.choose good)
    for bad in List.range opts.size do
      if bad == good then continue
      let some right := transition p s0 (.choose bad) | continue
      if story then
        match runToGraduationStart p c afterStoryTape right with
        | none => continue
        | some altGrad => if checkAltGrad altGrad then return true
      else
        let (title?, menus) := runSchoolToTransferTitle p afterTape right
        match title? with
        | some titleState =>
          match transition p titleState (.enter 1) with
          | none => continue
          | some afterInit =>
            match runToGraduationStart p c afterStoryTape afterInit with
            | none => continue
            | some altGrad => if checkAltGrad altGrad then return true
        | none =>
          -- Paired counterfactual repair: override one downstream menu only if BOTH `left` and
          -- `right` complete to `graduationStart` under the same repaired tape, with `left`
          -- preserving `guest`'s positive flags and `right` breaking them.
          let some left := left? | continue
          for (pos, visitIdx, chosen, optCount, _) in menus.reverse.take 5 do
            for alt in List.range optCount do
              if alt == chosen then continue
              let repairedTape := overrideTapeAt afterTape pos visitIdx alt optCount
              if let some altGrad := runSchoolToGrad repairedTape right then
                if checkAltGrad altGrad then
                  if let some leftGrad := runSchoolToGrad repairedTape left then
                    if posFlagsMatch leftGrad then return true
  return false

def graduationPrereqTask (p : Program) (c : Catalog) (claim : OptionGroupClaim) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let targets := eventTargets "Graduation"
  let card := graduationCard .tomoyo
  let plans := (objectives c [graduationStart, card]).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then some start.choices.current else start.choices.loaded
    let hasContribs := visits.any fun vs =>
      graduationChoices c choices vs &&
      choices.all fun ch =>
        vs.any fun (s, i) =>
          matchesCard c ch.choiceRef.nodeId s (.choose i) {current := []} &&
          contributes p targets s (.choose i)
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    hasContribs &&
    checkOptionGroupRun p c #[card] (fun _ _ => true) []
      start.state start.choices actions target
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroup", claim.eventKey "Graduation")
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

def graduationTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationGuest) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let required := if guest == .meiAndMisae then ["after_story_1430"] else []
  let card := graduationCard guest
  let plans := (objectives c (graduationStart :: required ++ [card])).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then some start.choices.current else start.choices.loaded
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    visits.any (graduationChoices c choices) &&
    (graduationFlags guest).all (fun (n,v) => start.state.regs.read ⟨.f,n⟩ == v) &&
    checkOptionGroupRun p c #[card] (fun _ _ => true) required
      start.state start.choices actions target &&
    graduationChoiceAffectsGuest p c claim guest start
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroup", claim.eventKey "Graduation")
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

private def graduationRequiredTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationGuest) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let required := if guest == .meiAndMisae then ["after_story_1430"] else []
  let card := graduationCard guest
  let plans := (objectives c (graduationStart :: required ++ [card])).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then some start.choices.current else start.choices.loaded
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    visits.any (graduationChoices c choices) &&
    (graduationFlags guest).all (fun (n,v) => start.state.regs.read ⟨.f,n⟩ == v) &&
    checkOptionGroupRun p c #[card] (fun _ _ => true) required
      start.state start.choices actions target &&
    graduationChoiceAffectsGuest p c claim guest start true
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroupRole", claim.eventKey "Graduation")
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

private def graduationBypassTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationGuest) (bypass : Guide.Ref) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let bypassStory := c.sectionsByNode[bypass.nodeId]? == some "after-story"
  let card := graduationCard guest
  let plans := (objectives c [graduationStart, card]).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then start.choices.current else start.choices.loaded.getD []
    let bpVisits := if bypassStory then start.choices.current else start.choices.loaded.getD []
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    !graduationChoices c choices visits &&
    choiceVisited c bypass.nodeId bpVisits &&
    checkOptionGroupRun p c #[card] (fun _ _ => true) []
      start.state start.choices actions target
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroupRole", claim.eventKey "Graduation")
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

private def eventBypassTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (evName : String) (bypass : Guide.Ref) : Option Task := do
  let targets := necessityTargets evName
  if targets.isEmpty then none
  let writeSites64 := if evName == "64HIT" then writeOnlySites p c "tomoyo_0520" else #[]
  let plans :=
    if evName == "64HIT" then
      let starts := (objectives c [bypass.nodeId]).toOption.getD []
      starts.flatMap fun obs => writeSites64.toList.map fun w => obs ++ [w]
    else
      targets.toList.flatMap fun dst => (objectives c [bypass.nodeId, dst]).toOption.getD []
  if plans.isEmpty then none
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(bypass.nodeId, dst)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    match withHistory p start.state start.choices actions with
    | none => false
    | some (endState, endChoices) =>
      let reached :=
        if evName == "64HIT" then
          let directWrite :=
            match actions, actions.getLast?, withHistory p start.state start.choices actions.dropLast with
            | a :: _, some last, some (t, _) =>
              (sitesFor c bypass.nodeId).any (fun o => o.matches start.state a start.choices) &&
              transition p t last == some target &&
              writeSites64.any (fun o => o.matches t last)
            | _, _, _ => false
          directWrite ||
            (targets.any (fun dst => checkEndpointsFrom p c bypass.nodeId dst names start.state start.choices actions target) &&
              reachesWriteSites p writeSites64 endState)
        else
          targets.any (fun dst => checkEndpointsFrom p c bypass.nodeId dst names start.state start.choices actions target)
      owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
      endState == target && reached &&
      !graduationChoices c choices endChoices.current
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  return {
    key := ("optionGroupRole", claim.eventKey evName)
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts
    titleStateOnly := evName != "64HIT" &&
      !((#[bypass.nodeId] ++ targets).any fun id => (sitesFor c id).any (·.fromSave)) }

private def omissionTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (evName : String) : Option Task := do
  let targets := necessityTargets evName
  let sites := necessitySites p c evName
  if targets.isEmpty || sites.isEmpty then none
  let choiceIds := claim.group.choices.toList.map (·.choiceRef.nodeId)
  let some firstChoice := choiceIds.head? | none
  let writeSites64 := if evName == "64HIT" then (writeOnlySites p c "tomoyo_0520").toList else []
  let plans :=
    if evName == "64HIT" then
      let starts := (objectives c choiceIds).toOption.getD []
      starts.flatMap fun obs => writeSites64.map fun w => obs ++ [w]
    else
      targets.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
  if plans.isEmpty then none
  let owned := ownsChoices c claim
  let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
  let accepts := fun cert => owned && checkOptionGroupOmission p c claim.group.choices sites cert
  let acceptsFrom := fun names start actions target =>
    owned && checkOptionGroupOmissionFrom p c claim.group.choices sites names start actions target
  return {
    key := ("optionGroupRole", claim.eventKey evName)
    plans, accepts, acceptsFrom := some acceptsFrom, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts
    titleStateOnly := evName != "64HIT" &&
      !(choiceIds.toArray ++ targets).any (fun id => (sitesFor c id).any (·.fromSave)) }

def optionGroupTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for claim in optionGroupClaims ch do
    unless validGroupStyles claim.group.choices && validGroupEvents claim.group.events &&
        validGroupRoles claim.group do continue
    let choiceIds := claim.group.choices.toList.map (·.choiceRef.nodeId)
    let some firstChoice := choiceIds.head? | continue
    for (ei, active) in claim.group.events.toList.enum do
      unless active do continue
      let some evName := Guide.eventMarkNames[ei]? | continue
      if evName == "Graduation" then
        if let some guest := claim.group.graduationGuest then
          work := work.push (graduationTask p c claim guest)
          if let some role := claim.roleFor evName then
            match role.role with
            | .required =>
              work := work.push (graduationRequiredTask p c claim guest)
            | .alternative =>
              if let some bp := role.bypass then
                work := work.push (graduationBypassTask p c claim guest bp)
            | _ => pure ()
        else
          work := work.push (graduationPrereqTask p c claim)
        continue
      let targets := eventTargets evName
      if targets.isEmpty then continue
      let plans := targets.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
      if plans.isEmpty then continue
      let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
      let owned := ownsChoices c claim
      let accepts := fun cert => owned && checkOptionGroup p c claim.group.choices targets cert
      let acceptsFrom := fun names start actions target =>
        owned && checkOptionGroupFrom p c claim.group.choices targets names start actions target
      work := work.push {
        key := ("optionGroup", claim.eventKey evName)
        plans, accepts
        acceptsFrom := some acceptsFrom
        indexed := some hits
        covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
        titleStateOnly := !(choiceIds.toArray ++ targets).any (fun id =>
          (sitesFor c id).any (·.fromSave)) }
      if let some role := claim.roleFor evName then
        match role.role with
        | .required | .requiredIfVisited =>
          if let some t := omissionTask p c claim evName then
            work := work.push t
        | .alternative =>
          if let some bp := role.bypass then
            if let some t := eventBypassTask p c claim evName bp then
              work := work.push t
        | .contributing => pure ()
  return work

/-- Corpus-bounded counterexample scan: inspect explored corpus runs reaching a Graduation
guest card to test whether any explored run reaches `graduationCard guest` without taking
`claim.group.choices`. Absence of a counterexample here is corpus-bounded evidence over `db`,
not a universal proof over all possible game histories. -/
private def graduationRequiredCounterexample (p : Program) (c : Catalog)
    (claim : OptionGroupClaim) (guest : Guide.GraduationGuest) (db : Corpus) : Bool := Id.run do
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let card := graduationCard guest
  for hit in db.jumps[(graduationStart, card)]?.getD #[] do
    let some run := db.traces[hit.trace]? | continue
    let actions := run.slice hit.start hit.stop
    let some start := replayStart p run.names (run.slice 0 hit.start) false | continue
    let some target := replay p start.state actions | continue
    unless matchesCard c graduationStart start.state .advance start.choices do continue
    unless checkOptionGroupRun p c #[card] (fun _ _ => true) [] start.state start.choices actions target do
      continue
    let visits := if story then start.choices.current else start.choices.loaded.getD []
    if !graduationChoices c claim.group.choices visits then
      return true
  return false

/-- Corpus-bounded counterexample scan: inspect explored corpus checkpoints reaching
`necessityTargets evName` to detect counterexamples for `required` or `requiredIfVisited`
and confirm optionality for `requiredIfVisited`. Returns `(hasCounterexample, sawWithoutMenu)`.
Absence of a counterexample here is corpus-bounded evidence over `db`, not a universal proof
over all possible game histories. -/
private def scanEventNecessity (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (evName : String) (requireMenuVisit : Bool) (db : Corpus) : Bool × Bool := Id.run do
  let targets := necessityTargets evName
  let writeSites64 := if evName == "64HIT" then writeOnlySites p c "tomoyo_0520" else #[]
  let mut hasCounterexample := false
  let mut sawWithoutMenu := false
  for dst in targets do
    for site in sitesFor c dst do
      for cp in db.pool[site.site.cursor]?.getD #[] do
        let some run := db.traces[cp.hit.trace]? | continue
        let some start := replayStart p run.names (run.slice 0 cp.hit.start) false | continue
        let act := site.site.action.getD .advance
        unless site.matches start.state act start.choices do continue
        if evName == "64HIT" && !reachesWriteSites p writeSites64 start.state then continue
        let tookChoices := graduationChoices c claim.group.choices start.choices.current
        let visitedMenu := menuVisited c claim.group.choices start.choices.current
        if !visitedMenu then sawWithoutMenu := true
        if requireMenuVisit then
          if visitedMenu && !tookChoices then hasCounterexample := true
        else
          if !tookChoices then hasCounterexample := true
        if hasCounterexample && (!requireMenuVisit || sawWithoutMenu) then
          return (hasCounterexample, sawWithoutMenu)
  return (hasCounterexample, sawWithoutMenu)

def optionGroupFindings (p : Program) (c : Catalog) (ch : Guide.Section) (db : Corpus)
    (proved : Proved) : Array Finding := Id.run do
  let mut rows := #[]
  for claim in optionGroupClaims ch do
    let groupKey := s!"{claim.nodeId}/{claim.groupIndex}"
    if !validGroupStyles claim.group.choices then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "invalid choice style sequence in optionGroup" none)
    else if !validGroupEvents claim.group.events then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "optionGroup must have 8 event flags with at least one active" none)
    else if !validGroupRoles claim.group then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "invalid graduationGuest or eventRoles metadata in optionGroup" none)
    else
      for (ei, active) in claim.group.events.toList.enum do
        unless active do continue
        let some evName := Guide.eventMarkNames[ei]? | continue
        let k := claim.eventKey evName
        if (eventTargets evName).isEmpty then
          rows := rows.push (finding "optionGroup" k "ERROR" "unknown event mark" none)
        else
          let steps := (proved[("optionGroup", k)]?).map (·.stop)
          rows := rows.push (result "optionGroup" k
            (steps.elim (.error "no checked event-contribution witness") .ok)
            s!"checked event contribution for {evName}")
          if let some role := claim.roleFor evName then
            match role.role with
            | .contributing => pure ()
            | .required =>
              if evName == "Graduation" then
                if let some guest := claim.group.graduationGuest then
                  if graduationRequiredCounterexample p c claim guest db then
                    rows := rows.push (finding "optionGroupRole" k "ERROR"
                      "counterexample: Graduation guest reached without required choice sequence" none)
                  else
                    let roleSteps := (proved[("optionGroupRole", k)]?).map (·.stop)
                    rows := rows.push (result "optionGroupRole" k
                      (roleSteps.elim (.error "no checked Graduation omission witness") .ok)
                      "witness-backed Graduation omission (no counterexample in explored corpus)")
              else if (necessityTargets evName).isEmpty then
                rows := rows.push (finding "optionGroupRole" k "ERROR"
                  s!"no necessity target defined for {evName}" none)
              else
                let (counterexample, _) := scanEventNecessity p c claim evName false db
                if counterexample then
                  rows := rows.push (finding "optionGroupRole" k "ERROR"
                    s!"counterexample: {evName} target reached without required choice sequence" none)
                else
                  let roleSteps := (proved[("optionGroupRole", k)]?).map (·.stop)
                  rows := rows.push (result "optionGroupRole" k
                    (roleSteps.elim (.error s!"no checked sibling-omission witness for {evName}") .ok)
                    s!"witness-backed sibling omission for {evName} (no counterexample in explored corpus)")
            | .requiredIfVisited =>
              if (necessityTargets evName).isEmpty then
                rows := rows.push (finding "optionGroupRole" k "ERROR"
                  s!"no necessity target defined for {evName}" none)
              else
                let (counterexample, sawWithoutMenu) := scanEventNecessity p c claim evName true db
                if counterexample then
                  rows := rows.push (finding "optionGroupRole" k "ERROR"
                    s!"counterexample: {evName} target reached after visiting menu without required choice" none)
                else if !sawWithoutMenu then
                  rows := rows.push (finding "optionGroupRole" k "EVIDENCE_GAP"
                    s!"no run reaching {evName} without visiting requiredIfVisited menu" none)
                else
                  let roleSteps := (proved[("optionGroupRole", k)]?).map (·.stop)
                  rows := rows.push (result "optionGroupRole" k
                    (roleSteps.elim (.error s!"no checked sibling-omission witness for {evName}") .ok)
                    s!"witness-backed conditional sibling omission for {evName} (no counterexample in explored corpus)")
            | .alternative =>
              let roleSteps := (proved[("optionGroupRole", k)]?).map (·.stop)
              rows := rows.push (result "optionGroupRole" k
                (roleSteps.elim (.error s!"no checked bypass witness for {evName}") .ok)
                s!"checked alternative bypass for {evName}")
  return rows

end Clannad.Verify
