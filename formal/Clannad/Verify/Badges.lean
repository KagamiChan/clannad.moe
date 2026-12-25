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

/-- Change only the current answer, verifying that the flipped event effect
belongs to the claimed character. -/
private def contributesForCharacter (p : Program) (evName char : String)
    (s : State) (a : Action) : Bool := Id.run do
  let .choose i := a | return false
  let some pos := s.cursor | return false
  let some ⟨line, .menu _ opts⟩ := p.fetch pos | return false
  let some (effect, want) := characterEventEffect evName char pos.scene line i | return false
  unless observeEffect p effect s i == some want do return false
  return (List.range opts.size).any fun j =>
    j != i && observeEffect p effect s j == some (!want)

/-- Every claimed answer changes a character-specific event prerequisite relative
to a sibling in the same VM state, and the run reaches an event milestone. -/
def OptionGroupParticipates (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName char : String) (cert : Certificate) : Prop :=
  validGroupStyles choices = true ∧
  validProfile p cert.names = true ∧
  Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m,
    Reachable p {names := cert.names} s ∧
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    OptionGroupRun p c (eventTargets evName) (contributesForCharacter p evName char)
      (choices.toList.map (·.choiceRef.nodeId)) s m cert.actions cert.target

def checkParticipates (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName char : String) (cert : Certificate) : Bool :=
  validGroupStyles choices &&
  validProfile p cert.names &&
  Epoch.sameRun.permits cert.actions &&
  match withHistory p {names := cert.names} {} cert.history with
  | none => false
  | some (s, m) =>
    checkOptionGroupRun p c (eventTargets evName) (contributesForCharacter p evName char)
      (choices.toList.map (·.choiceRef.nodeId)) s m cert.actions cert.target

def checkParticipatesFrom (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName char : String) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (target : State) : Bool :=
  validGroupStyles choices &&
  validProfile p names &&
  Epoch.sameRun.permits actions &&
  checkOptionGroupRun p c (eventTargets evName) (contributesForCharacter p evName char)
    (choices.toList.map (·.choiceRef.nodeId)) start.state start.choices actions target

theorem checkParticipates_sound {p : Program} {c : Catalog} {choices : Array Guide.GroupChoice}
    {evName char : String} {cert : Certificate}
    (h : checkParticipates p c choices evName char cert = true) :
    OptionGroupParticipates p c choices evName char cert := by
  simp only [checkParticipates, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hstyle, hprof⟩, hepoch⟩, hrun⟩ := h
  cases hist : withHistory p {names := cert.names} {} cert.history with
  | none => simp [hist] at hrun
  | some sm =>
    simp only [hist] at hrun
    exact ⟨hstyle, hprof, hepoch, sm.1, sm.2,
      replay_sound (withHistory_replay hist), hist, checkOptionGroupRun_sound hrun⟩

/-- Check whether a single card `cardId` was chosen in `visits` (newest first). -/
private def cardInVisits (c : Catalog) (cardId : String) (visits : MenuVisits) : Bool := Id.run do
  let mut history := visits
  for (s, i) in visits do
    history := history.tail
    if matchesCard c cardId s (.choose i) {current := history} then
      return true
  return false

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

/-- Evaluate a VM `.test` instruction's condition at `(scene, line)` in `s`. -/
private def evalTestAt (p : Program) (scene line : Nat) (s : State) : Bool :=
  match atLine p scene line with
  | .error _ => false
  | .ok pos =>
    match p.fetch pos with
    | some ⟨_, .test expr _⟩ => Expr.eval s.regs expr != 0
    | _ => false

private def prereqVisited (c : Catalog) (prereqRef : Option Guide.Ref) (visits : MenuVisits) : Bool :=
  prereqRef.all fun pr => cardInVisits c pr.nodeId visits

/-- Necessity witness: at a reachable menu visit (satisfying `prereqRef` if given),
taking the claimed choice reaches `targets` while taking a sibling choice on the
completed suffix tape reaches title without ever hitting `targets`. -/
def OptionGroupNecessity (p : Program) (c : Catalog) (firstChoice : String)
    (prereqRef : Option Guide.Ref) (targets : Array String) (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m good bad rest left right tape,
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    Reachable p {names := cert.names} s ∧ cert.actions = .choose good :: rest ∧
    good ≠ bad ∧
    matchesCard c firstChoice s (.choose good) m = true ∧
    prereqVisited c prereqRef m.current = true ∧
    transition p s (.choose good) = some left ∧
    transition p s (.choose bad) = some right ∧
    (suffixTape p left rest).map (completeTape p right) = some tape ∧
    BadgeRun p (targetSites c targets) tape true none {} left (recordChoice p m s (.choose good)) ∧
    BadgeRun p (targetSites c targets) tape false none {} right (recordChoice p m s (.choose bad))

private def necessityProof (p : Program) (c : Catalog) (firstChoice : String)
    (prereqRef : Option Guide.Ref) (targets : Array String) (cert : Certificate) :
    Option (PLift (OptionGroupNecessity p c firstChoice prereqRef targets cert)) := do
  if hp : validProfile p cert.names then
    if he : Epoch.sameRun.permits cert.actions then
      match hist : withHistory p {names := cert.names} {} cert.history, acts : cert.actions with
      | some (s, m), .choose good :: rest =>
        if hmatch : matchesCard c firstChoice s (.choose good) m then
          if hpre : prereqVisited c prereqRef m.current then
            let some pos := s.cursor | none
            let some ⟨_, .menu _ opts⟩ := p.fetch pos | none
            for bad in List.range opts.size do
              if diff : good ≠ bad then
                match l : transition p s (.choose good), r : transition p s (.choose bad) with
                | some left, some right =>
                  match ht : (suffixTape p left rest).map (completeTape p right) with
                  | some tape =>
                    let sites := targetSites c targets
                    let some yes := runArm p sites tape true 100000 none {} left
                      (recordChoice p m s (.choose good)) id | continue
                    let some no := runArm p sites tape false 100000 none {} right
                      (recordChoice p m s (.choose bad)) id | continue
                    return ⟨hp, he, s, m, good, bad, rest, left, right, tape, hist,
                      replay_sound (withHistory_replay hist), acts, diff, hmatch, hpre, l, r, ht,
                      yes.down, no.down⟩
                  | none => continue
                | _, _ => continue
            none
          else none
        else none
      | _, _ => none
    else none
  else none

def checkNecessity (p : Program) (c : Catalog) (firstChoice : String)
    (prereqRef : Option Guide.Ref) (targets : Array String) (cert : Certificate) : Bool :=
  (necessityProof p c firstChoice prereqRef targets cert).isSome

def checkNecessityFrom (p : Program) (c : Catalog) (firstChoice : String)
    (prereqRef : Option Guide.Ref) (targets : Array String) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (_target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions do return false
  let .choose good :: rest := actions | return false
  let s := start.state
  let m := start.choices
  unless matchesCard c firstChoice s (.choose good) m do return false
  unless prereqRef.all fun pr => cardInVisits c pr.nodeId m.current do return false
  let some pos := s.cursor | return false
  let some ⟨_, .menu _ opts⟩ := p.fetch pos | return false
  let sites := targetSites c targets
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

theorem checkNecessity_sound {p : Program} {c : Catalog} {firstChoice : String}
    {prereqRef : Option Guide.Ref} {targets : Array String} {cert : Certificate}
    (h : checkNecessity p c firstChoice prereqRef targets cert = true) :
    OptionGroupNecessity p c firstChoice prereqRef targets cert :=
  ((necessityProof p c firstChoice prereqRef targets cert).get h).down

/-- Excludes witness: at the menu of `firstChoice`, taking a sibling `alt` reaches
the excluded candidate's scene (`exclTargets`), while taking `firstChoice` on the
completed suffix tape reaches title without ever hitting `exclTargets`. -/
def OptionGroupExcludes (p : Program) (c : Catalog) (firstChoice : String)
    (exclTargets : Array String) (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m alt good rest left right tape,
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    Reachable p {names := cert.names} s ∧ cert.actions = .choose alt :: rest ∧
    alt ≠ good ∧
    matchesCard c firstChoice s (.choose good) m = true ∧
    transition p s (.choose alt) = some left ∧
    transition p s (.choose good) = some right ∧
    (suffixTape p left rest).map (completeTape p right) = some tape ∧
    BadgeRun p (targetSites c exclTargets) tape true none {} left (recordChoice p m s (.choose alt)) ∧
    BadgeRun p (targetSites c exclTargets) tape false none {} right (recordChoice p m s (.choose good))

private def excludesProof (p : Program) (c : Catalog) (firstChoice : String)
    (exclTargets : Array String) (cert : Certificate) :
    Option (PLift (OptionGroupExcludes p c firstChoice exclTargets cert)) := do
  if hp : validProfile p cert.names then
    if he : Epoch.sameRun.permits cert.actions then
      match hist : withHistory p {names := cert.names} {} cert.history, acts : cert.actions with
      | some (s, m), .choose alt :: rest =>
        for site in sitesFor c firstChoice do
          let some (.choose good) := site.site.action | continue
          if diff : alt ≠ good then
            if hmatch : matchesCard c firstChoice s (.choose good) m then
              match l : transition p s (.choose alt), r : transition p s (.choose good) with
              | some left, some right =>
                match ht : (suffixTape p left rest).map (completeTape p right) with
                | some tape =>
                  let sites := targetSites c exclTargets
                  let some yes := runArm p sites tape true 100000 none {} left
                    (recordChoice p m s (.choose alt)) id | continue
                  let some no := runArm p sites tape false 100000 none {} right
                    (recordChoice p m s (.choose good)) id | continue
                  return ⟨hp, he, s, m, alt, good, rest, left, right, tape, hist,
                    replay_sound (withHistory_replay hist), acts, diff, hmatch, l, r, ht,
                    yes.down, no.down⟩
                | none => continue
              | _, _ => continue
        none
      | _, _ => none
    else none
  else none

def checkExcludes (p : Program) (c : Catalog) (firstChoice : String)
    (exclTargets : Array String) (cert : Certificate) : Bool :=
  (excludesProof p c firstChoice exclTargets cert).isSome

def checkExcludesFrom (p : Program) (c : Catalog) (firstChoice : String)
    (exclTargets : Array String) (names : NameMode) (start : EdgeStart)
    (actions : List Action) (_target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions do return false
  let .choose alt :: rest := actions | return false
  let s := start.state
  let m := start.choices
  let sites := targetSites c exclTargets
  for site in sitesFor c firstChoice do
    let some (.choose good) := site.site.action | continue
    unless alt != good do continue
    unless matchesCard c firstChoice s (.choose good) m do continue
    let some left := transition p s (.choose alt) | continue
    let some right := transition p s (.choose good) | continue
    let some tape := (suffixTape p left rest).map (completeTape p right) | continue
    if (runArm p sites tape true 100000 none {} left
        (recordChoice p m s (.choose alt)) id).isNone then continue
    if (runArm p sites tape false 100000 none {} right
        (recordChoice p m s (.choose good)) id).isNone then continue
    return true
  return false

theorem checkExcludes_sound {p : Program} {c : Catalog} {firstChoice : String}
    {exclTargets : Array String} {cert : Certificate}
    (h : checkExcludes p c firstChoice exclTargets cert = true) :
    OptionGroupExcludes p c firstChoice exclTargets cert :=
  ((excludesProof p c firstChoice exclTargets cert).get h).down

/-- Priority witness: at `spec.startCard`, all candidate branch conditions in
`spec.conds` hold simultaneously in the VM state, and execution enters
`spec.higherTargets` without hitting `spec.lowerTargets`. -/
def OptionGroupPriority (p : Program) (c : Catalog) (spec : PrioritySpec)
    (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m,
    Reachable p {names := cert.names} s ∧
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    matchesCard c spec.startCard s .advance m = true ∧
    spec.conds.all (fun (sc, ln) => evalTestAt p sc ln s) = true ∧
    OptionGroupRun p c spec.higherTargets (fun _ _ => true) [] s m cert.actions cert.target

def checkPriority (p : Program) (c : Catalog) (spec : PrioritySpec)
    (cert : Certificate) : Bool :=
  validProfile p cert.names &&
  Epoch.sameRun.permits cert.actions &&
  match withHistory p {names := cert.names} {} cert.history with
  | none => false
  | some (s, m) =>
    matchesCard c spec.startCard s .advance m &&
    spec.conds.all (fun (sc, ln) => evalTestAt p sc ln s) &&
    checkOptionGroupRun p c spec.higherTargets (fun _ _ => true) [] s m cert.actions cert.target

def checkPriorityFrom (p : Program) (c : Catalog) (spec : PrioritySpec)
    (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) : Bool :=
  validProfile p names &&
  Epoch.sameRun.permits actions &&
  matchesCard c spec.startCard start.state .advance start.choices &&
  spec.conds.all (fun (sc, ln) => evalTestAt p sc ln start.state) &&
  checkOptionGroupRun p c spec.higherTargets (fun _ _ => true) [] start.state start.choices actions target

theorem checkPriority_sound {p : Program} {c : Catalog} {spec : PrioritySpec}
    {cert : Certificate} (h : checkPriority p c spec cert = true) :
    OptionGroupPriority p c spec cert := by
  simp only [checkPriority, Bool.and_eq_true] at h
  obtain ⟨⟨hprof, hepoch⟩, hrest⟩ := h
  cases hist : withHistory p {names := cert.names} {} cert.history with
  | none => simp [hist] at hrest
  | some sm =>
    simp only [hist, Bool.and_eq_true] at hrest
    obtain ⟨⟨hstart, hconds⟩, hrun⟩ := hrest
    exact ⟨hprof, hepoch, sm.1, sm.2, replay_sound (withHistory_replay hist), hist,
      hstart, hconds, checkOptionGroupRun_sound hrun⟩

/-- Check that a suffix action sequence never matches `avoid`. -/
private def runAvoidsCard (p : Program) (c : Catalog) (avoid : String)
    (s : State) (m : Choices) : List Action → Bool
  | [] => true
  | a :: rest =>
    if matchesCard c avoid s a m then false
    else match transition p s a with
      | none => false
      | some next => runAvoidsCard p c avoid next (recordChoice p m s a) rest

/-- Bypass witness: a reachable run satisfying `bypassRef` (or the alternative
Graduation flags) reaches the target milestone without taking the group's choices. -/
def OptionGroupBypass (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName : String) (bypassRef : Guide.Ref) (story : Bool) (guest? : Option Attendance)
    (useGuestFlags : Bool) (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ s m,
    Reachable p {names := cert.names} s ∧
    withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
    match guest? with
    | some guest =>
      let visits := if story then some m.current else m.loaded
      matchesCard c graduationStart s .advance m = true ∧
      (if useGuestFlags then
        guest.flags.all (fun (n,v) => s.regs.read ⟨.f,n⟩ == v)
       else
        visits.all (fun v => !graduationChoices c choices v)) = true ∧
      (if bypassRef.nodeId == "nagisa_1660" then
        s.regs.read ⟨.f, 29⟩ == 1
       else
        m.current.any (fun _ => false) ||
          (m.loaded.any (cardInVisits c bypassRef.nodeId)) ||
          cardInVisits c bypassRef.nodeId m.current) = true ∧
      OptionGroupRun p c #[guest.card] (fun _ _ => true) [] s m cert.actions cert.target
    | none =>
      choices.all (fun ch => runAvoidsCard p c ch.choiceRef.nodeId s m cert.actions) = true ∧
      OptionGroupRun p c (eventTargets evName) (fun _ _ => true) [bypassRef.nodeId] s m cert.actions cert.target

def checkBypassFrom (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName : String) (bypassRef : Guide.Ref) (story : Bool) (guest? : Option Attendance)
    (useGuestFlags : Bool) (names : NameMode) (start : EdgeStart) (actions : List Action)
    (target : State) : Bool :=
  validProfile p names &&
  Epoch.sameRun.permits actions &&
  match guest? with
  | some guest =>
    let visits := if story then some start.choices.current else start.choices.loaded
    let bypassOk :=
      if bypassRef.nodeId == "nagisa_1660" then
        start.state.regs.read ⟨.f, 29⟩ == 1
      else
        start.choices.loaded.any (cardInVisits c bypassRef.nodeId) ||
        cardInVisits c bypassRef.nodeId start.choices.current
    matchesCard c graduationStart start.state .advance start.choices &&
    (if useGuestFlags then
      guest.flags.all (fun (n,v) => start.state.regs.read ⟨.f,n⟩ == v)
     else
      visits.all (fun v => !graduationChoices c choices v)) &&
    bypassOk &&
    checkOptionGroupRun p c #[guest.card] (fun _ _ => true) [] start.state start.choices actions target
  | none =>
    choices.all (fun ch => runAvoidsCard p c ch.choiceRef.nodeId start.state start.choices actions) &&
    checkOptionGroupRun p c (eventTargets evName) (fun _ _ => true) [bypassRef.nodeId] start.state start.choices actions target

def checkBypass (p : Program) (c : Catalog) (choices : Array Guide.GroupChoice)
    (evName : String) (bypassRef : Guide.Ref) (story : Bool) (guest? : Option Attendance)
    (useGuestFlags : Bool) (cert : Certificate) : Bool :=
  (replayStart p cert.names cert.history false).any fun start =>
    checkBypassFrom p c choices evName bypassRef story guest? useGuestFlags cert.names start cert.actions cert.target

def OptionGroupClaim.eventKey (claim : OptionGroupClaim) (evName : String) : String :=
  s!"{claim.nodeId}/{claim.groupIndex}:{evName}"

def OptionGroupClaim.claimKey (claim : OptionGroupClaim) (ci : Nat) (tag : String) : String :=
  s!"{claim.nodeId}/{claim.groupIndex}:claim/{ci}:{tag}"

/-- The first answer belongs to the claimed menu. Ordered replay checks
the remaining answers, which may belong to later menus in the section. -/
private def ownsChoices (c : Catalog) (claim : OptionGroupClaim) : Bool := Id.run do
  let some sectionId := c.sectionsByNode[claim.nodeId]? | return false
  let some first := claim.group.choices[0]? | return false
  return c.menuPairs.contains (claim.nodeId, first.choiceRef.nodeId) &&
    claim.group.choices.all fun choice =>
      choice.choiceRef.sectionId == sectionId &&
      c.sectionsByNode[choice.choiceRef.nodeId]? == some sectionId

def graduationTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Attendance) (taskKey : Option String := none) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let required := if guest == .meiAndMisae then ["after_story_1430"] else []
  let plans := (objectives c (graduationStart :: required ++ [guest.card])).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, guest.card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then some start.choices.current else start.choices.loaded
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    visits.any (graduationChoices c choices) &&
    guest.flags.all (fun (n,v) => start.state.regs.read ⟨.f,n⟩ == v) &&
    checkOptionGroupRun p c #[guest.card] (fun _ _ => true) required
      start.state start.choices actions target
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroup", taskKey.getD (claim.eventKey "Graduation"))
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

private def claimTag : Guide.EventClaim → String
  | .participates ev char att _ =>
    s!"participates:{ev}:{att.getD (char.getD "unknown")}"
  | .necessity ev scope _ =>
    let sc := match scope with | .always => "always" | .ifMenuVisited => "ifMenuVisited"
    s!"necessity:{ev}:{sc}"
  | .bypass ev role _ _ =>
    let rl := match role with | .redundant => "redundant" | .alternative => "alternative"
    s!"bypass:{ev}:{rl}"
  | .priority ev higher lower _ _ =>
    s!"priority:{ev}:{higher}>{lower}"
  | .excludes ev char =>
    s!"excludes:{ev}:{char}"

def optionGroupTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for claim in optionGroupClaims ch do
    unless validGroupStyles claim.group.choices && validGroupEvents claim.group.events do continue
    let choiceIds := claim.group.choices.toList.map (·.choiceRef.nodeId)
    let some firstChoice := choiceIds.head? | continue
    let owned := ownsChoices c claim
    let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
    let sibs := (ch.edges.filter fun e => e.fromId == claim.nodeId && e.to != firstChoice).map (·.to)
    -- Base event-contribution checks (for all active events, reading Graduation from eventClaims).
    for (ei, active) in claim.group.events.toList.enum do
      unless active do continue
      let some evName := Guide.eventMarkNames[ei]? | continue
      if evName == "Graduation" then
        if let some guest := graduationAttendance claim.group then
          work := work.push (graduationTask p c claim guest)
        continue
      let targets := eventTargets evName
      if targets.isEmpty then continue
      let plans := targets.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
      if plans.isEmpty then continue
      let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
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
    -- Structured eventClaims verifiers (one sound task per declared claim).
    for (ci, ec) in (claim.group.eventClaims.getD #[]).toList.enum do
      let k := claim.claimKey ci (claimTag ec)
      match ec with
      | .participates ev char? att? _ =>
        if ev == "Graduation" then
          if let some guest := att?.bind Attendance.ofString? then
            work := work.push (graduationTask p c claim guest (some k))
        else if let some char := char? then
          let targets := eventTargets ev
          let plans := targets.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
          let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
          let accepts := fun cert => owned && checkParticipates p c claim.group.choices ev char cert
          let acceptsFrom := fun names start actions target =>
            owned && checkParticipatesFrom p c claim.group.choices ev char names start actions target
          work := work.push {
            key := ("optionGroup", k)
            plans, accepts
            acceptsFrom := some acceptsFrom
            indexed := some hits
            covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
            titleStateOnly := !(choiceIds.toArray ++ targets).any (fun id =>
              (sitesFor c id).any (·.fromSave)) }
      | .necessity ev _ prereqRef =>
        let targets := necessityTargets ev prereqRef claim.nodeId claim.group
        if !targets.isEmpty then
          let plans := targets.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
          let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
          let accepts := fun cert => owned && checkNecessity p c firstChoice prereqRef targets cert
          let acceptsFrom := fun names start actions target =>
            owned && checkNecessityFrom p c firstChoice prereqRef targets names start actions target
          work := work.push {
            key := ("optionGroup", k)
            plans, accepts
            acceptsFrom := some acceptsFrom
            indexed := some hits
            covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
            titleStateOnly := !(choiceIds.toArray ++ targets).any (fun id =>
              (sitesFor c id).any (·.fromSave)) }
      | .bypass ev _ bypassRef att? =>
        if ev == "Graduation" then
          let useGuestFlags := att?.isSome
          if let some guest := att?.bind Attendance.ofString? <|> graduationAttendance claim.group then
            let plans := (objectives c [graduationStart, guest.card]).toOption.getD []
            let hits := fun (db : Corpus) => db.jumps[(graduationStart, guest.card)]?.getD #[]
            let accepts := fun cert => owned && checkBypass p c claim.group.choices ev bypassRef story (some guest) useGuestFlags cert
            let acceptsFrom := fun names start actions target =>
              owned && checkBypassFrom p c claim.group.choices ev bypassRef story (some guest) useGuestFlags names start actions target
            work := work.push {
              key := ("optionGroup", k)
              plans, accepts
              acceptsFrom := some acceptsFrom
              indexed := some hits
              covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts) }
        else
          let targets := eventTargets ev
          let plans := sibs.toList.flatMap fun sib =>
            targets.toList.flatMap fun dst => (objectives c [bypassRef.nodeId, sib, dst]).toOption.getD []
          let hits := fun (db : Corpus) => targets.flatMap fun dst => db.jumps[(bypassRef.nodeId, dst)]?.getD #[]
          let accepts := fun cert => owned && checkBypass p c claim.group.choices ev bypassRef story none false cert
          let acceptsFrom := fun names start actions target =>
            owned && checkBypassFrom p c claim.group.choices ev bypassRef story none false names start actions target
          work := work.push {
            key := ("optionGroup", k)
            plans, accepts
            acceptsFrom := some acceptsFrom
            indexed := some hits
            covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
            titleStateOnly := !(choiceIds.toArray ++ #[bypassRef.nodeId] ++ targets).any (fun id =>
              (sitesFor c id).any (·.fromSave)) }
      | .priority ev higher lower _ _ =>
        if let some spec := prioritySpec ev higher lower then
          let plans := spec.higherTargets.toList.flatMap fun dst =>
            (objectives c [spec.startCard, dst]).toOption.getD []
          let hits := fun (db : Corpus) => spec.higherTargets.flatMap fun dst =>
            db.jumps[(spec.startCard, dst)]?.getD #[]
          let accepts := fun cert => owned && checkPriority p c spec cert
          let acceptsFrom := fun names start actions target =>
            owned && checkPriorityFrom p c spec names start actions target
          work := work.push {
            key := ("optionGroup", k)
            plans, accepts
            acceptsFrom := some acceptsFrom
            indexed := some hits
            covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
            titleStateOnly := !(#[spec.startCard] ++ spec.higherTargets).any (fun id =>
              (sitesFor c id).any (·.fromSave)) }
      | .excludes ev char =>
        let exclTargets := excludedTargets ev char
        if !exclTargets.isEmpty then
          let plans := sibs.toList.flatMap fun sib =>
            exclTargets.toList.flatMap fun dst => (objectives c [sib, dst]).toOption.getD []
          let hits := fun (db : Corpus) => sibs.flatMap fun sib =>
            exclTargets.flatMap fun dst => db.jumps[(sib, dst)]?.getD #[]
          let accepts := fun cert => owned && checkExcludes p c firstChoice exclTargets cert
          let acceptsFrom := fun names start actions target =>
            owned && checkExcludesFrom p c firstChoice exclTargets names start actions target
          work := work.push {
            key := ("optionGroup", k)
            plans, accepts
            acceptsFrom := some acceptsFrom
            indexed := some hits
            covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
            titleStateOnly := !(sibs ++ exclTargets).any (fun id =>
              (sitesFor c id).any (·.fromSave)) }
  return work

/-- Universal corpus consistency check for `necessity (always)`:
returns true if any trace in `db` reaches `targets` without taking `claim.group.choices`. -/
private def hasAlwaysNecessityCounterexample (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (evName : String) (targets : Array String) (db : Corpus) : Bool := Id.run do
  let choices := claim.group.choices
  if evName == "Graduation" then
    let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
    for dst in targets do
      for hit in db.jumps[(graduationStart, dst)]?.getD #[] do
        let some run := db.traces[hit.trace]? | continue
        let some start := replayStart p run.names (run.slice 0 hit.start) false | continue
        let visits := if story then some start.choices.current else start.choices.loaded
        if visits.any (fun v => !graduationChoices c choices v) then
          return true
    return false
  else
    for ((_, dst), hits) in db.jumps do
      unless targets.contains dst do continue
      for hit in hits do
        let some run := db.traces[hit.trace]? | continue
        let some stopState := replayStart p run.names (run.slice 0 hit.stop) true | continue
        if stopState.choices.loaded.isSome then continue
        if !graduationChoices c choices stopState.choices.current then
          return true
    return false

/-- Universal corpus consistency check for `excludes`:
returns true if any trace in `db` takes `firstChoice` and still reaches `exclTargets`. -/
private def hasExcludesCounterexample (firstChoice : String) (exclTargets : Array String)
    (db : Corpus) : Bool :=
  exclTargets.any fun dst => !(db.jumps[(firstChoice, dst)]?.getD #[]).isEmpty

def optionGroupFindings (p : Program) (c : Catalog) (ch : Guide.Section)
    (db : Corpus) (proved : Proved) : Array Finding := Id.run do
  let mut rows := #[]
  for claim in optionGroupClaims ch do
    let groupKey := s!"{claim.nodeId}/{claim.groupIndex}"
    if !validGroupStyles claim.group.choices then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "invalid choice style sequence in optionGroup" none)
    else if !validGroupEvents claim.group.events then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "optionGroup must have 8 event flags with at least one active" none)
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
      let firstChoice := (claim.group.choices[0]?).map (·.choiceRef.nodeId) |>.getD ""
      for (ci, ec) in (claim.group.eventClaims.getD #[]).toList.enum do
        let k := claim.claimKey ci (claimTag ec)
        match ec with
        | .necessity ev .always prereqRef =>
          let targets := necessityTargets ev prereqRef claim.nodeId claim.group
          if hasAlwaysNecessityCounterexample p c claim ev targets db then
            rows := rows.push (finding "optionGroup" k "ERROR"
              s!"always-necessity claim for {ev} contradicted by bypassing run in corpus" none)
          else
            let steps := (proved[("optionGroup", k)]?).map (·.stop)
            rows := rows.push (result "optionGroup" k
              (steps.elim (.error s!"no checked necessity witness for {ev}") .ok)
              s!"checked eventClaim {claimTag ec}")
        | .excludes ev char =>
          let exclTargets := excludedTargets ev char
          if hasExcludesCounterexample firstChoice exclTargets db then
            rows := rows.push (finding "optionGroup" k "ERROR"
              s!"excludes claim for {char} in {ev} contradicted by corpus run" none)
          else
            let steps := (proved[("optionGroup", k)]?).map (·.stop)
            rows := rows.push (result "optionGroup" k
              (steps.elim (.error s!"no checked excludes witness for {char} in {ev}") .ok)
              s!"checked eventClaim {claimTag ec}")
        | _ =>
          let steps := (proved[("optionGroup", k)]?).map (·.stop)
          rows := rows.push (result "optionGroup" k
            (steps.elim (.error s!"no checked eventClaim witness for {claimTag ec}") .ok)
            s!"checked eventClaim {claimTag ec}")
  return rows

end Clannad.Verify
