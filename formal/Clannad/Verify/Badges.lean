import Clannad.RoutePartition
import Clannad.Graduation
import Clannad.Verify.Graph
import Clannad.Verify.EventNecessity
import Clannad.Verify.Formula
import Clannad.Verify.ChoiceImpact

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

private theorem BadgeRun.wins {p : Program} {sites : Array CardSite} {tape : InputTape}
    {required : Option (Array CardSite)} {counts : VisitCounts} {s : State} {m : Choices}
    {want : Bool} (arm : BadgeRun p sites tape want required counts s m) (yes : want) :
    RoutePartition.Win p sites (s,m) := by
  induction arm with
  | title no _ => exact Bool.noConfusion (no.symm.trans yes)
  | @hit pos _ a _ u t mem _ cur _ step h =>
    exact .finish (a := a) (y := (t,recordChoice p mem u a)) ⟨by simp [cur],step,rfl⟩ h
  | @step _ _ _ a _ _ _ _ cur _ step _ _ ih =>
    exact .back (a := a) ⟨by simp [cur],step,rfl⟩ ih

/-- Carry the proof of the prefix as an erased continuation. Only a checked
hit or a legal title can discharge it, never a control-cycle cutoff. -/
private structure ArmCursor (p : Program) (sites : Array CardSite) (tape : InputTape)
    (want : Bool) (goal : Prop) where
  pending : Option (Array CardSite)
  counts : VisitCounts
  state : State
  memory : Choices
  finish : BadgeRun p sites tape want pending counts state memory → goal

private def runArm (p : Program) (sites : Array CardSite) (tape : InputTape) (want : Bool)
    (required : Option (Array CardSite)) (start : State) (memory : Choices) :
    Option (PLift (BadgeRun p sites tape want required {} start memory)) := do
  let mut arm : ArmCursor p sites tape want (BadgeRun p sites tape want required {} start memory) :=
    ⟨required,{},start,memory,id⟩
  let mut progress := RunProgress.start start.cursor start.stack
  repeat
    let ⟨pending,counts,s,m,finish⟩ := arm
    match cur : s.cursor with
    | none =>
      match pending with
      | none => if h : want = false then return ⟨finish (.title h cur)⟩ else none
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
            | none => if h : want = true then return ⟨finish (.hit h cur inp tr hit)⟩ else none
            | some _ => none
          | false =>
            progress ← progress.input pos s.stack a t.cursor tape counts
            arm := ⟨pending.filter (fun cards => !cards.any (·.matches s a m)), next, t,
              recordChoice p m s a, fun rest => finish (.step cur inp tr hit rest)⟩
  none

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
generator only: both arms are checked again against the same completed tape.
Appending a missing answer never changes an earlier visit. Thus a completed
run without a school save can witness transfer loss, but not guest absence.
On interrupted generation leave that question to the full replay. -/
private def fillTape (p : Program) (start : State) (recorded : InputTape)
    (pivot : Option Cursor := none) : InputTape × Bool := Id.run do
  let mut tape := recorded
  let mut transferred := false
  let mut counts : VisitCounts := {}
  let mut s := start
  let mut progress := RunProgress.start s.cursor s.stack
  repeat
    let some pos := s.cursor | return (tape, transferred)
    let room := p.narrationRoom pos
    if room > 0 then
      s := s.afterNarrations pos room
      progress := progress.skip room
      continue
    -- Generated answers are not an infinite supply of fresh inputs.
    -- Allow one rotation through the options at each new menu, then
    -- require control progress until another recorded input is consumed.
    if schoolTransfer p pos true then transferred := true
    let mut generated := false
    if let some (.menu _ opts) := (p.fetch pos).map Instr.op then
      let entries := tape[pos]?.getD #[]
      let n := counts[pos]?.getD 0
      if n == entries.size then
        if opts.isEmpty then break
        generated := n - (recorded[pos]?.getD #[]).size < opts.size
        let offset := if pivot == some pos then 1 else 0
        tape := tape.insert pos (entries.push (.choose ((n + offset) % opts.size)))
    let some (a,next) := inputAt p tape counts pos | break
    let some t := transition p s a | break
    let some more := progress.step pos s.stack a t.cursor (generated ||
      (a != .advance && counts[pos]?.getD 0 < (recorded[pos]?.getD #[]).size)) | break
    progress := more
    counts := next
    s := t
  return (tape, true)

def completeTape (p : Program) (start : State) (recorded : InputTape)
    (pivot : Option Cursor := none) : InputTape :=
  (fillTape p start recorded pivot).1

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
                    let some yes := runArm p sites tape true none left
                      (recordChoice p m s (.choose good)) | continue
                    let some no := runArm p sites tape false (requiredVisit c badge opt) right
                      (recordChoice p m s (.choose bad)) | continue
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
    if (runArm p sites tape true none left
        (recordChoice p m s (.choose good))).isNone then continue
    if (runArm p sites tape false (requiredVisit c badge opt) right
        (recordChoice p m s (.choose bad))).isNone then continue
    return true
  return false

theorem checkBadgeExit_sound {p : Program} {c : Catalog} {badge opt : String}
    {sources targets : Array String} {cert : Certificate}
    (h : checkBadgeExit p c badge opt sources targets cert = true) :
    BadgeExit p c badge opt targets cert ∧
    (sources.any fun src => targets.any fun dst => checkEndpoints p c src dst cert) = true :=
  ⟨((exitProof p c badge opt targets cert).get (Bool.and_eq_true_iff.mp h).1).down,
    (Bool.and_eq_true_iff.mp h).2⟩

/-- The replay and the universal cut refer to the same intervention.
One answer wins and no legal continuation of the other can win. -/
theorem exitFork {p : Program} {c : Catalog} {badge opt : String}
    {targets sources : Array String} {cert : Certificate}
    {g : Solver.Graph} {srcs : List String} {hint : Cursor → List Nat}
    (proof : checkBadgeExit p c badge opt sources targets cert)
    (cut : RouteExclusion.certifyExits p g c srcs targets hint) (mem : opt ∈ srcs) :
    ∃ s m good bad, withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      good ≠ bad ∧ matchesCard c opt s (.choose bad) m ∧
      RoutePartition.Keeps p (targetSites c targets) (s,m) (.choose good) ∧
      ¬ RoutePartition.Keeps p (targetSites c targets) (s,m) (.choose bad) := by
  obtain ⟨_,_,s,m,good,bad,_,left,_,_,hist,reach,_,diff,answer,clear,step,_,_,yes,_⟩ :=
    (checkBadgeExit_sound proof).1
  exact ⟨s,m,good,bad,hist,diff,answer,
    ⟨_,⟨by cases h : s.cursor <;> simp [transition,h,enterTitle] at step ⊢,step,rfl⟩,
      .inr (yes.wins rfl)⟩,
    RoutePartition.exitArm (x := (s,m)) (i := bad) cut mem reach answer clear⟩

def SameRun (p : Program) (s t : State) : Prop :=
  ∃ actions, Epoch.sameRun.permits actions = true ∧ replay p s actions = some t

def BadgeReachable (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) : Prop :=
  validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
  ∃ dst ∈ targets, checkEndpoints p c src dst cert = true ∧
    ∃ s m t n a z, Reachable p {names := cert.names} s ∧
      withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      cert.actions.head? = some a ∧ matchesCard c src s a m = true ∧
      SameRun p s t ∧ withHistory p s m cert.actions.dropLast = some (t,n) ∧
      cert.actions.getLast? = some z ∧ matchesCard c dst t z n = true ∧
      RoutePartition.Keeps p (sitesFor c dst) (s,m) a

private def reachableProof (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) : Option (PLift (BadgeReachable p c src targets cert)) := do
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
                if hz : RoutePartition.finishes p (sitesFor c dst.val) (t,n) z cert.target then
                  if ok : checkEndpoints p c src dst.val cert then
                    return ⟨hp,he,dst.val,dst.property,ok,s,m,t,n,a,z,
                      replay_sound (withHistory_replay hist),hist,first,ha,
                      ⟨_,hs,withHistory_replay path⟩,path,last,
                      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).2,
                      (RoutePartition.firstAction first last) ▸
                        RoutePartition.pullback hs path (RoutePartition.finishes_sound hz)⟩
              none
            | none => none
          else none
        | _,_,_ => none
      else none
    else none
  else none

def checkBadgeReachable (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (cert : Certificate) := (reachableProof p c src targets cert).isSome

/-- Cached-prefix variant of `checkBadgeReachable` when `start` is already the
result of `withHistory` on the certificate's history prefix. -/
def checkBadgeReachableFrom (p : Program) (c : Catalog) (src : String) (targets : Array String)
    (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions &&
      Epoch.sameRun.permits actions.dropLast do return false
  let some a := actions.head? | return false
  let some z := actions.getLast? | return false
  unless matchesCard c src start.state a start.choices do return false
  let some (t,n) := withHistory p start.state start.choices actions.dropLast | return false
  return targets.any fun dst =>
    RoutePartition.finishes p (sitesFor c dst) (t,n) z target &&
      checkEndpointsFrom p c src dst names start.state start.choices actions target

theorem checkBadgeReachable_sound {p : Program} {c : Catalog} {src : String} {targets : Array String}
    {cert : Certificate} (h : checkBadgeReachable p c src targets cert = true) :
    BadgeReachable p c src targets cert :=
  ((reachableProof p c src targets cert).get h).down

/-- Replay both legal answers at one menu with the same subsequent inputs.
An inherited badge must be observed on the positive arm before the grant. -/
def EnterContrast (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (s : State) (m : Choices) (actions : List Action) : Prop :=
  ∃ good bad rest left right recorded pivot tape,
    actions = .choose good :: rest ∧ good ≠ bad ∧
    matchesCard c opt s (.choose good) m = true ∧
    (targetSites c targets).any (·.matches s (.choose bad) m) = false ∧
    transition p s (.choose good) = some left ∧ transition p s (.choose bad) = some right ∧
    suffixTape p left rest = some recorded ∧ tape = completeTape p right recorded pivot ∧
    BadgeRun p (targetSites c targets) tape true (requiredVisit c badge opt) {} left
      (recordChoice p m s (.choose good)) ∧
    BadgeRun p (targetSites c targets) tape false none {} right (recordChoice p m s (.choose bad))

private def contrastProof (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (s : State) (m : Choices) (actions : List Action) :
    Option (PLift (EnterContrast p c badge opt targets s m actions)) := do
  match acts : id actions with
  | .choose good :: rest =>
    let some pos := s.cursor | none
    let some (.menu _ opts) := (p.fetch pos).map Instr.op | none
    if hit : matchesCard c opt s (.choose good) m then
      let sites := targetSites c targets
      match l : transition p s (.choose good) with
      | none => none
      | some left =>
        match ht : suffixTape p left rest with
        | none => none
        | some recorded =>
          for bad in [:opts.size] do
            if diff : good ≠ bad then
              if clear : sites.any (·.matches s (.choose bad) m) = false then
                match r : transition p s (.choose bad) with
                | none => continue
                | some right =>
                  -- The default answer at a sibling-only menu can recover
                  -- the route. Try a different answer at each such menu,
                  -- without changing any input from the certificate.
                  let base := completeTape p right recorded
                  let pivots := base.toList.filterMap fun (k,_) =>
                    if recorded.contains k then none else some (some k)
                  for pivot in none :: pivots do
                    let tape := completeTape p right recorded pivot
                    let some no := runArm p sites tape false none right
                      (recordChoice p m s (.choose bad)) | continue
                    let some yes := runArm p sites tape true (requiredVisit c badge opt) left
                      (recordChoice p m s (.choose good)) | continue
                    return ⟨good,bad,rest,left,right,recorded,pivot,tape,acts,diff,hit,clear,
                      l,r,ht,rfl,yes.down,no.down⟩
          none
    else none
  | _ => none

def BadgeEnter (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (cert : Certificate) : Prop :=
  BadgeReachable p c opt targets cert ∧
    ∃ s m, withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      EnterContrast p c badge opt targets s m cert.actions

def checkBadgeEnter (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (cert : Certificate) :=
  checkBadgeReachable p c opt targets cert &&
    (withHistory p {names := cert.names} {} cert.history).any fun (s,m) =>
      (contrastProof p c badge opt targets s m cert.actions).isSome

def checkBadgeEnterFrom (p : Program) (c : Catalog) (badge opt : String) (targets : Array String)
    (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) :=
  checkBadgeReachableFrom p c opt targets names start actions target &&
    (contrastProof p c badge opt targets start.state start.choices actions).isSome

theorem checkBadgeEnter_sound {p : Program} {c : Catalog} {badge opt : String}
    {targets : Array String} {cert : Certificate}
    (h : checkBadgeEnter p c badge opt targets cert = true) :
    BadgeEnter p c badge opt targets cert := by
  obtain ⟨reach,contrast⟩ := Bool.and_eq_true_iff.mp h
  cases hist : withHistory p {names := cert.names} {} cert.history <;> rw [hist] at contrast
  · contradiction
  case some pair => exact ⟨checkBadgeReachable_sound reach, pair.1, pair.2, hist,
    ((contrastProof p c badge opt targets pair.1 pair.2 cert.actions).get contrast).down⟩

def BadgeClaim.key (q : BadgeClaim) := s!"{q.id}:{q.badge.effect}:{q.badge.key}"

def badgeTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for q in badgeClaims ch do
    let targets := routeTargets q.badge.key
    let pairs := q.sources.flatMap fun src => targets.map (src,·)
    let plans := pairs.toList.flatMap fun (src,dst) => (objectives c [src,dst]).toOption.getD []
    if plans.isEmpty then continue
    let hits := fun (db : Corpus) => pairs.flatMap fun pair => db.jumps[pair]?.getD #[]
    let accepts := if q.badge.effect == "enter" then
        if q.automatic then checkBadgeReachable p c q.id targets
        else checkBadgeEnter p c q.id q.optionId targets
      else checkBadgeExit p c q.id q.optionId q.sources targets
    let acceptsFrom := if q.badge.effect == "enter" then
        if q.automatic then checkBadgeReachableFrom p c q.id targets
        else checkBadgeEnterFrom p c q.id q.optionId targets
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

/-- Precision hints for independent register chains. These only choose a
projection and group related answers. All sources, writes, control flow and
targets are checked against the supplied program, including unlisted sites. -/
private def exitSlice (route : String) (c : Cursor) : List Nat :=
  match route, c.scene with
  | "yoshino", _ => [616]
  | _, 6800 | _, 6802 => [37,38,45]
  | "kappei", 416 | "kappei", 4418 => [3,9,320,405,410,610]
  | "kappei", 5418 => [11,212,213,214,215,320,410,500,501,504,505,610]
  | "kappei", 422 => [11,320,814]
  | "kappei", _ => [320,610,838]
  | "kotomi", 3415 => [300,404,405,410]
  | "kotomi", 415 => [1,404,405,410]
  | "kotomi", 416 => [400,404,405,410]
  | "kotomi", _ => if c.scene < 4430 then [404,405,410] else [412,413,415]
  | "tomoyo", 415 => [1,11,215,216,218]
  | "tomoyo", 2415 | "tomoyo", 416 | "tomoyo", 417 => [201,203,204,208,212,213,214,215]
  | "tomoyo", 2418 | "tomoyo", 2419 | "tomoyo", 421 | "tomoyo", 2421 => [209,210,211,212,213,214,215]
  | "tomoyo", 4418 => [3,9,213,214,215,405]
  | "tomoyo", 4420 => [9,213,214,215,410]
  | "tomoyo", _ => [214,215,216,217,218,221,222]
  | "misae", 415 | "misae", 416 | "misae", 417 | "misae", 418 => [3,630,631,632,635]
  | "misae", _ => [410,610,635,636]
  | "fuko", 417 | "fuko", 418 | "fuko", 1417 | "fuko", 1418 => [126,128,130,145,819]
  | "fuko", 1511 | "fuko", 1516 => [144,145,147]
  | "fuko", 415 | "fuko", 416 | "nagisa", 415 | "nagisa", 416 => [1,2,3,6,9,11]
  | "fuko", _ => [11,19,20]
  | "nagisa", 4418 => [9,11,405]
  | "nagisa", 6421 | "nagisa", 6423 | "nagisa", 6424 => [11,16,136]
  | "nagisa", _ | "koumura", _ => [32,836,837]
  | _, 2422 => [215,218]
  | _, 6421 => [11]
  | _, 4420 => [410]
  | "mei", _ => [17,307]
  | "yukine", 5418 | "yukine", 5422 => [500,501,504,505]
  | "yukine", _ => [307,511,514]
  | "kyou", _ | "ryou", _ =>
    if c.scene < 3428 then [300,301,305,306,307] else [308,309,310,311,312,313]
  | _, _ => []

/-- Run once on the final report, independently of the paired replay.
Only refine a failed batch to individual answers for diagnostics. -/
def exitExclusionFindings (p : Program) (g : Solver.Graph) (c : Catalog)
    (chapters : Array Guide.Section) : Array Finding := Id.run do
  let exits := (chapters.flatMap badgeClaims).filter (·.badge.effect == "exit")
  let mut rows := #[]
  for route in (exits.toList.map (·.badge.key)).eraseDups do
    let claims := exits.filter (·.badge.key == route)
    let check := fun sources => RouteExclusion.certifyExits p g c sources (routeTargets route) (exitSlice route)
    if check (claims.toList.map (·.optionId)) then continue
    let failures := claims.filter fun q => !check [q.optionId]
    for q in failures do
      rows := rows.push (finding "exitExclusion" q.key "ERROR"
        "cannot certify same-run exclusion after this route exit" none)
  return rows

/-- Check for a kernel-proved same-run exclusion contradicting an `enter` badge
when no witness has proved it. Only an independent VM impossibility proof
(`RouteExclusion.certifyExits`) emits `ERROR`; an unwitnessed badge without
an exclusion proof (including an unmapped target) remains an `EVIDENCE_GAP`. -/
private def enterContradicted (p : Program) (g : Solver.Graph) (c : Catalog)
    (id route : String) : Bool :=
  RouteExclusion.certifyExits p g c [id] (routeTargets route) (exitSlice route)

/-- Production passes `(p, graph, catalog)` to reject provably unreachable
`enter` badges even without a corpus. The two-argument form is the replay-only
view for witness diagnostics. -/
def badgeFindings (ch : Guide.Section) (proved : Proved)
    (vm : Option (Program × Solver.Graph × Catalog) := none) : Array Finding := Id.run do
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
      if steps.isNone && b.effect == "enter" && vm.any (fun (p,g,c) =>
          enterContradicted p g c q.id b.key) then
        rows := rows.push (error "VM proves this answer cannot reach the route target in the same run")
      else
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

/-- Verify that every route-commit option in `public/*` reaches its declared target route
and never reaches any target of any other School Life route in the same run. -/
def commitExclusivityFindings (p : Program) (graph : Solver.Graph) (c : Catalog)
    (ch : Guide.Section) (db : Corpus) (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  for claim in commitClaims ch do
    let key := s!"{claim.menuId}:{claim.optionId}:{claim.targetSection}"
    let ownKeys := sectionRouteKeys claim.targetSection
    let ownTargets := Std.HashSet.ofList (ownKeys.flatMap routeTargets).toList
    let excluded := (schoolRouteKeys.filter (!ownKeys.contains ·)).flatMap routeTargets
    if certify && !RouteExclusion.certify p graph c claim.optionId excluded then
      rows := rows.push (finding "commitExclusivity" key "ERROR"
        "cannot certify exclusion of the other School Life routes" none)
      continue
    let otherTargets := Std.HashSet.ofList excluded.toList
    let mut sawOption := false
    let mut sawOwn := false
    let mut violation : Option (Nat × String) := none
    for (tIdx, rowsObs) in db.observations.toList.enum do
      let mut inCommit := false
      for row in rowsObs do
        match row with
        | .enter _ => inCommit := false
        | .cards _ ids _ =>
          if ids.contains claim.optionId then
            inCommit := true
            sawOption := true
          if inCommit then
            for id in ids do
              if ownTargets.contains id then sawOwn := true
              if otherTargets.contains id && violation.isNone then
                violation := some (tIdx, id)
        | _ => pure ()
      if violation.isSome then break
    match violation with
    | some (tIdx, badTarget) =>
      rows := rows.push (finding "commitExclusivity" key "ERROR"
        s!"trace {tIdx} reached non-target route card {badTarget} after commit option {claim.optionId}" none)
    | none =>
      if sawOption && sawOwn then
        rows := rows.push (finding "commitExclusivity" key "PASS"
          s!"reached {claim.targetSection} after {claim.optionId} with no conflicting replay" none)
      else
        rows := rows.push (finding "commitExclusivity" key "EVIDENCE_GAP"
          s!"no witness reaching {claim.targetSection} via {claim.optionId}" none)
  return rows

/-- Verify ending-only exclusion claims: executing the source card (when the optional
precondition holds) never reaches any excluded target in the same run, while every
declared reachable target is witnessed in the same run. -/
private partial def positiveWhenRefs : Guide.ConditionFormula → List String
  | .picked ref | .observed ref => [ref.nodeId]
  | .all items => items.toList.flatMap positiveWhenRefs
  | _ => []

/-- A preserved target cannot rescue an unconditional exclusion already
contradicted by a legal same-run replay. Observation offsets are hints only. -/
def refuteEndingExclusion (p : Program) (c : Catalog) (db : Corpus) (src : String)
    (ex : Guide.EndingExclusion) (hit : Hit) : Bool :=
  ex.«when».isNone && (extract db p hit).toOption.any
    (checkBadgeReachable p c src (ex.excludedTargets.map (·.nodeId)))

theorem refuteEndingExclusion_sound {p : Program} {c : Catalog} {db : Corpus} {src : String}
    {ex : Guide.EndingExclusion} {hit : Hit}
    (h : refuteEndingExclusion p c db src ex hit = true) :
    ex.«when» = none ∧ ∃ cert, BadgeReachable p c src (ex.excludedTargets.map (·.nodeId)) cert := by
  simp only [refuteEndingExclusion, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  cases candidate : (extract db p hit).toOption <;> simp [candidate] at h
  exact ⟨h.1, _, checkBadgeReachable_sound h.2⟩

/-- Only atoms in the activation condition can affect a later source visit. -/
private def activationIds (ex : Guide.EndingExclusion) : List String :=
  (ex.«when».map formulaRefs |>.getD []).map (·.1.nodeId)

/-- Stop dispatching this task on either a preserved target or a checked
counterexample. Only the former can supply positive evidence to the report. -/
private def endingExclusionResolved (p : Program) (c : Catalog) (db : Corpus)
    (srcId dstId : String) (ex : Guide.EndingExclusion) : Bool := Id.run do
  let watched := activationIds ex
  for trace in [:db.observations.size] do
    let mut seen : Std.HashSet String := {}
    let mut start : Option Nat := none
    for row in db.observations[trace]! do
      match row with
      | .enter _ =>
        seen := {}
        start := none
      | .cards _ ids step =>
        if start.isNone && ids.contains srcId && ex.«when».all (evalSeenFormula seen) then
          start := some step
        if let some first := start then
          if ids.contains dstId then return true
          if ex.excludedTargets.any (fun ref => ids.contains ref.nodeId) &&
              refuteEndingExclusion p c db srcId ex ⟨first,step+1,trace⟩ then return true
        if start.isNone && !watched.isEmpty then
          for id in ids do if watched.contains id then seen := seen.insert id
      | _ => pure ()
  return false

def endingExclusionTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for n in ch.nodes do
    for (idx, ex) in (n.endingExclusions.getD #[]).toList.enum do
      let srcId := ex.choiceId.getD n.id
      let reportKey := ("endingExclusion", s!"{n.id}/{idx}:{srcId}")
      let whenRefs := ex.«when».map positiveWhenRefs |>.getD []
      for target in ex.reachableTargets do
        let dstId := target.nodeId
        let plans := (objectives c (whenRefs ++ [srcId, dstId])).toOption.getD []
        if plans.isEmpty then continue
        let hits := fun (db : Corpus) => db.jumps[(srcId, dstId)]?.getD #[]
        work := work.push {
          key := ("endingExclusionTarget", s!"{n.id}/{idx}:{srcId}:{dstId}")
          reportKey
          plans
          accepts := checkBadgeReachable p c srcId #[dstId]
          acceptsFrom := some (checkBadgeReachableFrom p c srcId #[dstId])
          indexed := some hits
          covered := fun db => endingExclusionResolved p c db srcId dstId ex
          titleStateOnly := !((whenRefs.toArray ++ #[srcId, dstId]).any fun id =>
            (sitesFor c id).any (·.fromSave))
        }
  return work

def endingExclusionFindings (p : Program) (graph : Solver.Graph) (c : Catalog)
    (ch : Guide.Section) (db : Corpus) (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  for n in ch.nodes do
    for (idx, ex) in (n.endingExclusions.getD #[]).toList.enum do
      let srcId := ex.choiceId.getD n.id
      let key := s!"{n.id}/{idx}:{srcId}"
      -- For a picked precondition prove the stronger exclusion starting
      -- at that earlier pick, even if the source is never visited.
      let trigger := match ex.«when» with
        | none => some srcId
        | some (.picked ref) => some ref.nodeId
        | _ => none
      let excluded := ex.excludedTargets.map (·.nodeId)
      if certify && ((sitesFor c srcId).isEmpty ||
          !trigger.any (fun id => RouteExclusion.certify p graph c id excluded)) then
        rows := rows.push (finding "endingExclusion" key "ERROR"
          "cannot certify same-run exclusion of the declared endings" none)
        continue
      let exclSet := Std.HashSet.ofList excluded.toList
      let reachList := ex.reachableTargets.toList.map (·.nodeId)
      let watched := activationIds ex
      let mut sawSource := false
      let mut reached : Std.HashSet String := {}
      let mut violation : Option (Nat × String) := none
      for (tIdx, rowsObs) in db.observations.toList.enum do
        let mut seen : Std.HashSet String := {}
        let mut active := false
        for row in rowsObs do
          match row with
          | .enter _ =>
            seen := {}
            active := false
          | .cards _ ids _ =>
            if !active && ids.contains srcId then
              if ex.«when».all (evalSeenFormula seen) then
                active := true
                sawSource := true
            if active then
              for id in ids do
                if exclSet.contains id && violation.isNone then
                  violation := some (tIdx, id)
                if reachList.contains id then
                  reached := reached.insert id
            else if !watched.isEmpty then
              for id in ids do if watched.contains id then seen := seen.insert id
          | _ => pure ()
        if violation.isSome then break
      match violation with
      | some (tIdx, badTarget) =>
        rows := rows.push (finding "endingExclusion" key "ERROR"
          s!"trace {tIdx} reached excluded target {badTarget} after {srcId}" none)
      | none =>
        if !sawSource then
          rows := rows.push (finding "endingExclusion" key "EVIDENCE_GAP"
            s!"no witness executing {srcId}" none)
        else if let some missing := reachList.find? (!reached.contains ·) then
          rows := rows.push (finding "endingExclusion" key "EVIDENCE_GAP"
            s!"no witness reaching preserved target {missing} after {srcId}" none)
        else
          rows := rows.push (finding "endingExclusion" key "PASS"
            s!"replayed {reachList.length} target(s) after {srcId} with no excluded outcome observed" none)
  return rows

private def changesEffect (p : Program) (s : State) (i : Nat) (effect : EventEffect)
    (want : Bool) : Bool := Id.run do
  let some pos := s.cursor | return false
  let some ⟨_, .menu _ opts⟩ := p.fetch pos | return false
  unless observeEffect p effect s i == some want do return false
  return (List.range opts.size).any fun j =>
    j != i && observeEffect p effect s j == some (!want)

/-- Change only the current answer. The selected branch must produce
the event-specific outcome and a sibling must produce the opposite. -/
private def contributes (p : Program) (targets : Array String) (s : State) (a : Action) : Bool := Id.run do
  let .choose i := a | return false
  let some pos := s.cursor | return false
  let some ins := p.fetch pos | return false
  let some (effect, want) := eventEffect targets pos.scene ins.line i | return false
  return changesEffect p s i effect want

/-- Script effects on the terminal answer distinguish the candidates and
scene variants. The replay still has to realize that effect and reach the
milestone. No display text or guide menu identity enters the comparison. -/
private def eventSubject (group : Guide.OptionGroup) (event : String)
    (effect : EventEffect) (want : Bool) : Bool := Id.run do
  let people := group.participants.getD #[]
  let has := fun (who : String) => people == #[who]
  let isSpell := event == "Spell"
  let appears := (group.appearances.getD #[]).contains event
  if isSpell then
    let scene := match effect with
      | .increment 3 | .increment 306 => "storage"
      | .increment 2 | .increment 201 | .increment 204 | .increment 208
      | .increment 209 | .increment 214 | .visit 2418 512 => "both"
      | _ => "spell"
    unless group.spellScene == some scene do return false
  if let .increment 306 := effect then
    return group.sistersScene == some (if want then "special" else "standard") &&
      people.isEmpty && !appears
  if group.sistersScene.isSome then return false
  let (subject, direct) := match effect with
    | .increment 2 => (if group.choices.size == 1 then people.isEmpty else has "nagisa", false)
    | .increment 3 => (has "nagisa", true)
    | .increment 17 => (if want then has "akio" else people.isEmpty, false)
    | .increment 201 | .increment 204 | .increment 209 | .visit 2418 512 => (has "tomoyo", false)
    | .increment 208 => (has "tomoyo", event == "FakeGF")
    | .increment 214 => (has "tomoyo", isSpell)
    | .increment 220 => (has "koumura", false)
    | .increment 223 => (has "kyou", true)
    | .increment 130 | .visit 1418 288 => (has "fuko", false)
    | .increment 128 => (has "fuko", ["64HIT", "Spell", "FakeGF"].contains event)
    | .increment 630 => (has "misae", false)
    | .increment 631 => (has "misae", event == "64HIT")
    | .increment 632 => (has "misae", true)
    | .increment 500 => (has "yukine", true)
    | .visit 419 365 | .visit 419 386 => (has "yukine", false)
    | .increment 812 => (has "yoshino", false)
    | .increment 300 => (has "ryou", false)
    | .increment 830 => (if want then people.isEmpty else
        people == #["akio", "nagisa"], false)
    | .visit 6426 1935 => (has "akio", false)
    | _ => (people.isEmpty, false)
  return subject && appears == direct

private def subjectMatches (p : Program) (c : Catalog) (group : Guide.OptionGroup)
    (event : String) : Bool := Id.run do
  let some last := group.choices.back? | return false
  let sites := sitesFor c last.choiceRef.nodeId
  return !sites.isEmpty && sites.all fun site => Id.run do
    let some (.choose answer) := site.site.action | return false
    let pos := site.site.cursor
    let some ins := p.fetch pos | return false
    let some (effect, want) := eventEffect (eventTargets event) pos.scene ins.line answer | return false
    return eventSubject group event effect want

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

private def cannotContribute (p : Program) (c : Catalog) (targets : Array String) (id : String) : Bool :=
  let sites := sitesFor c id
  !sites.isEmpty && sites.all fun g =>
    match g.site.action with
    | some (.choose i) =>
      (p.fetch g.site.cursor).any fun ins =>
        match eventEffect targets g.site.cursor.scene ins.line i with
        | some (effect,true) => ChoiceImpact.excludesEffect p g.site.cursor i effect
        | _ => false
    | _ => false

private theorem cannotContribute_sound {p : Program} {c : Catalog} {targets : Array String}
    {id : String} {s : State} {a : Action} {m : Choices}
    (h : cannotContribute p c targets id = true) (hit : matchesCard c id s a m = true)
    (effect : contributes p targets s a = true) : False := by
  obtain ⟨i,hi,matched⟩ := Array.any_eq_true.mp hit
  have bad := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i hi
  split at bad <;> try contradiction
  rename_i answer act
  simp only [CardSite.matches, Observation.matches, act, Option.all_some, Bool.and_eq_true,
    beq_iff_eq] at matched
  obtain ⟨⟨⟨⟨⟨⟨cur,_⟩,rfl⟩,_⟩,_⟩,_⟩,_⟩ := matched
  cases fetch : p.fetch (sitesFor c id)[i].site.cursor <;>
    simp only [fetch,Option.any_none,Option.any_some] at bad <;> try contradiction
  split at bad <;> try contradiction
  rename_i ins outcome event
  have notHit := ChoiceImpact.excludesEffect_sound bad cur
  simp [contributes, cur, fetch, event, changesEffect, notHit] at effect
  split at effect <;> contradiction

/-- Ordered contribution requires every answer, even when other answers
alone suffice to reach the event. -/
def refuteContributions (p : Program) (c : Catalog) (targets : Array String)
    (ids : List String) : Bool :=
  ids.any (cannotContribute p c targets)

theorem refuteContributions_sound {p : Program} {c : Catalog} {targets : Array String}
    {ids : List String} {s u : State} {m : Choices} {actions : List Action}
    (h : refuteContributions p c targets ids = true) :
    ¬ OptionGroupRun p c targets (contributes p targets) ids s m actions u := by
  intro run
  induction run <;> simp only [refuteContributions,List.any_cons,List.any_nil,Bool.or_eq_true] at h <;> try contradiction
  rename_i both _ _ ih
  obtain ⟨hit,effect⟩ := Bool.and_eq_true_iff.mp both
  exact h.elim (fun bad => cannotContribute_sound bad hit effect) ih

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

private def checkGroupSites (p : Program) (targets : Array (Array CardSite))
    (effect : State → Action → Bool) :
    List (Array CardSite) → State → Choices → List Action → State → Bool
  | _, _, _, [], _ => false
  | [], s, m, a :: rest, u =>
    match transition p s a with
    | none => false
    | some t =>
      if targets.any (fun dst => dst.any (·.matches s a m)) && replay p t rest == some u then
        true
      else
        checkGroupSites p targets effect [] t (recordChoice p m s a) rest u
  | cid :: cids, s, m, a :: rest, u =>
    match transition p s a with
    | none => false
    | some t =>
      let nextPending := if (cid.any (·.matches s a m) && effect s a) then cids else cid :: cids
      checkGroupSites p targets effect nextPending t (recordChoice p m s a) rest u

/-- Resolve each declaration once. The ordered pending list still advances
only when the actual visit satisfies its guard and contribution check. -/
def checkOptionGroupRun (p : Program) (c : Catalog) (targets : Array String)
    (effect : State → Action → Bool) (pending : List String) :=
  checkGroupSites p (targets.map (sitesFor c)) effect (pending.map (sitesFor c))

theorem checkOptionGroupRun_sound {p : Program} {c : Catalog} {targets : Array String}
    {effect : State → Action → Bool} {pending : List String} {s u : State}
    {m : Choices} {actions : List Action}
    (h : checkOptionGroupRun p c targets effect pending s m actions u = true) :
    OptionGroupRun p c targets effect pending s m actions u := by
  induction actions generalizing pending s m with
  | nil => simp [checkOptionGroupRun, checkGroupSites] at h
  | cons a rest ih =>
    cases pending with
    | nil =>
      simp only [checkOptionGroupRun, List.map_nil, List.map_cons, checkGroupSites] at h
      cases tr : transition p s a with
      | none => simp [tr] at h
      | some t =>
        simp only [tr] at h
        split at h
        · rename_i hcond
          rw [Bool.and_eq_true, Array.any_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨i, hi, hmatch⟩, hrep⟩ := hcond
          rw [Array.getElem_map] at hmatch
          exact .hit (Array.getElem_mem (by simpa using hi : i < targets.size)) hmatch tr hrep
        · exact .skip tr (ih h)
    | cons cid cids =>
      simp only [checkOptionGroupRun, List.map_nil, List.map_cons, checkGroupSites] at h
      cases tr : transition p s a with
      | none => simp [tr] at h
      | some t =>
        simp only [tr] at h
        by_cases hm : ((sitesFor c cid).any (·.matches s a m) && effect s a) = true
        · simp only [hm, ↓reduceIte] at h
          exact .matchChoice hm tr (ih h)
        · have hmf : ((sitesFor c cid).any (·.matches s a m) && effect s a) = false := Bool.eq_false_iff.mpr hm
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
private def selectedInOrder (c : Catalog) (choices : Array Guide.GroupChoice)
    (visits : MenuVisits) : Bool := Id.run do
  let mut pending := choices.toList.reverse
  let mut history := visits
  for (s,i) in visits do
    history := history.tail
    let choice :: rest := pending | break
    if matchesCard c choice.choiceRef.nodeId s (.choose i) {current := history} then
      pending := rest
  return pending.isEmpty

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

private def companionCard (guest : Guide.GraduationEffect) : Option String :=
  if guest == .meiAndMisae then some Graduation.companion else none

/-- The two legs restart their visit counts at the same entry boundary.
The negative school-transfer arm must finish normally without the save. -/
def guestDifference (p : Program) (c : Catalog) (guest : Guide.GraduationEffect) (story : Bool)
    (left right : State) (schoolTape storyTape : InputTape) : Bool :=
  (Graduation.outcomeProof p c guest story schoolTape storyTape right false).isSome &&
  (Graduation.outcomeProof p c guest story schoolTape storyTape left true).isSome

theorem guestDifference_sound {p c guest story left right schoolTape storyTape}
    (ok : guestDifference p c guest story left right schoolTape storyTape = true) :
    Graduation.Outcome p c guest story schoolTape storyTape left true ∧
    Graduation.Outcome p c guest story schoolTape storyTape right false :=
  ⟨((Graduation.outcomeProof _ _ _ _ _ _ _ _).get (Bool.and_eq_true_iff.mp ok).2).down,
   ((Graduation.outcomeProof _ _ _ _ _ _ _ _).get (Bool.and_eq_true_iff.mp ok).1).down⟩

/-- A new menu may call for a non-default answer. A recorded later choice
may also need changing to keep both routes open. Any such change applies
to *both* arms and cannot serve as the intervention. -/
private def findGuestDifference (p : Program) (c : Catalog) (guest : Guide.GraduationEffect) (story : Bool)
    (left right : State) (recorded storyTape : InputTape) :
    Option {t // guestDifference p c guest story left right t storyTape = true} := Id.run do
  let compare := fun t => guestDifference p c guest story left right t storyTape
  if story then
    if h : compare {} then return some ⟨{},h⟩
    return none
  let tryTape := fun (recorded : InputTape) => Id.run do
    let (base, possible) := fillTape p right recorded
    if possible || guest == .schoolTransfer then
      if h : compare base then return some (⟨base,h⟩ : Subtype fun t => compare t = true)
    for (pos, _) in base.toList do
      if recorded.contains pos then continue
      let (alt, possible) := fillTape p right recorded (some pos)
      if possible || guest == .schoolTransfer then
        if h : compare alt then return some ⟨alt,h⟩
    return none
  if let some t := tryTape recorded then return some t
  let mut edits : Array (Cursor × Array Action) := #[]
  for (pos, acts) in recorded.toList do
    if acts.size != 1 then continue
    let some (Action.choose orig) := acts[0]? | continue
    let some ⟨_, .menu _ opts⟩ := p.fetch pos | continue
    for i in [:opts.size] do
      if i != orig then edits := edits.push (pos, #[.choose i])
  for (idx, (pos, acts)) in edits.toList.enum do
    let changed := recorded.insert pos acts
    if let some t := tryTape changed then return some t
    for (q, alt) in edits.extract 0 idx do
      if let some t := tryTape (changed.insert q alt) then return some t
  return none

/-- Intervene on the terminal answer of the ordered group, at a recorded
school or story visit. Both continuations must use the very same tapes. -/
def GraduationContrast (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationEffect) (start : EdgeStart) : Prop :=
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let visits := if story then start.choices.current else start.choices.loaded.getD []
  claim.group.graduationGuest = some guest ∧
  ∃ choice s good bad i left right schoolTape storyTape,
    claim.group.choices.back? = some choice ∧ visits[i]? = some (s,good) ∧
    (∀ initial, Recorded p initial {} start.state start.choices → Reachable p initial s) ∧
    matchesCard c choice.choiceRef.nodeId s (.choose good) {current := visits.drop (i+1)} = true ∧
    selectedInOrder c claim.group.choices.pop (visits.drop (i+1)) = true ∧
    (guest = .schoolTransfer → start.state.cursor = some ⟨6800,7369⟩ ∧
      ∃ path, Graduation.Tour p start.state [] path) ∧
    good ≠ bad ∧ transition p s (.choose good) = some left ∧ transition p s (.choose bad) = some right ∧
    Graduation.Outcome p c guest story schoolTape storyTape left true ∧
    Graduation.Outcome p c guest story schoolTape storyTape right false

/-- Keep the local invitation test separate from the later attendance
contrast. The transfer case instead requires the original ceremony, which
can occur several title entries after the school save. -/
private def localInvitation (p : Program) (claim : OptionGroupClaim)
    (guest : Guide.GraduationEffect) (s : State) (good : Nat) : Bool :=
  if guest == .schoolTransfer then contributes p (eventTargets "Graduation") s (.choose good)
  else
    let direct := match guest with
      | .twins => some 14
      | .meiAndMisae => some 21
      | .koukoSchool => some 26
      | .koukoStory => some 615
      | _ => none
    (guest == .twins || (claim.group.appearances.getD #[]).contains "Graduation") ==
      direct.any (fun flag => changesEffect p s good (.increment flag) true)

private def contrastWitness (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationEffect) (start : EdgeStart) : Option (PLift (GraduationContrast p c claim guest start)) := do
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let visits := if story then start.choices.current else start.choices.loaded.getD []
  let storyTape := mergeAnswerInputs (tapeFromVisits start.choices.current) start.inputs
  if bound : claim.group.graduationGuest = some guest then
    match last : claim.group.choices.back? with
    | none => none
    | some choice =>
      for i in [:visits.length] do
        match atVisit : visits[i]? with
        | none => continue
        | some (s,good) =>
          let history := visits.drop (i+1)
          if hit : matchesCard c choice.choiceRef.nodeId s (.choose good) {current := history} then
            if prior : selectedInOrder c claim.group.choices.pop history then
              guard (localInvitation p claim guest s good)
              let ceremony ← (show Option (PLift (guest = .schoolTransfer →
                  start.state.cursor = some ⟨6800,7369⟩ ∧ ∃ path, Graduation.Tour p start.state [] path)) from do
                if transfer : guest = .schoolTransfer then
                  if pos : start.state.cursor = some ⟨6800,7369⟩ then
                    let path ← Graduation.tour p start.state
                    return ⟨fun _ => ⟨pos,path.val,path.property⟩⟩
                  else none
                else return ⟨fun h => absurd h transfer⟩)
              let some pos := s.cursor | none
              let some ⟨_, .menu _ opts⟩ := p.fetch pos | none
              let afterTape := tapeFromVisits (visits.take i)
              let afterStoryTape := if story then mergeAnswerInputs afterTape start.inputs else storyTape
              for bad in [:opts.size] do
                if diff : good ≠ bad then
                  match l : transition p s (.choose good), r : transition p s (.choose bad) with
                  | some left, some right =>
                    let some tape := findGuestDifference p c guest story left right afterTape afterStoryTape | continue
                    return ⟨⟨bound,choice,s,good,bad,i,left,right,tape.val,afterStoryTape,last,
                      atVisit,fun _ run => Graduation.visit_reachable (story := story) (visit := (s,good))
                        run (List.mem_of_getElem? atVisit),hit,prior,ceremony.down,diff,l,r,guestDifference_sound tape.property⟩⟩
                  | _, _ => continue
              none
            else none
      none
  else none

def checkGraduationContrast (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationEffect) (start : EdgeStart) :=
  (contrastWitness p c claim guest start).isSome

theorem checkGraduationContrast_sound {p c claim guest start}
    (ok : checkGraduationContrast p c claim guest start = true) :
    GraduationContrast p c claim guest start :=
  ((contrastWitness p c claim guest start).get ok).down

def graduationTask (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (guest : Guide.GraduationEffect) : Task :=
  let choices := claim.group.choices
  let owned := ownsChoices c claim
  let story := c.sectionsByNode[claim.nodeId]? == some "after-story"
  let required := (companionCard guest).toList
  let plans := (objectives c (graduationStart :: required ++ [guest.card])).toOption.getD []
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, guest.card)]?.getD #[]
  let check := fun (names : NameMode) (start : EdgeStart) (actions : List Action) (target : State) =>
    let visits := if story then some start.choices.current else start.choices.loaded
    owned && validGroupStyles choices && validProfile p names && Epoch.sameRun.permits actions &&
    matchesCard c graduationStart start.state .advance start.choices &&
    visits.any (selectedInOrder c choices) &&
    guest.flags.all (fun (n,v) => start.state.regs.read ⟨.f,n⟩ == v) &&
    checkOptionGroupRun p c #[guest.card] (fun _ _ => true) required
      start.state start.choices actions target &&
    checkGraduationContrast p c claim guest start
  let accepts := fun (cert : Certificate) =>
    (replayStart p cert.names cert.history false).any fun start =>
      check cert.names start cert.actions cert.target
  { key := ("optionGroup", claim.eventKey "Graduation")
    plans, accepts, acceptsFrom := some check, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

/-- A required contribution needs a positive replay at the completion
milestone, not just any of the earlier contribution sites. -/
private def completionWitness (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (event : String) (start : EdgeStart) (actions : List Action) (target : State) : Bool := Id.run do
  let choices := claim.group.choices.toList.map (·.choiceRef.nodeId)
  unless checkOptionGroupRun p c (EventNecessity.targets event) (contributes p (eventTargets event))
      choices start.state start.choices actions target do return false
  if event != "64HIT" then return true
  let sites := EventNecessity.sites p c event
  if let some (last, _) := withHistory p start.state start.choices actions.dropLast then
    if actions.getLast? == some .advance && sites.any (·.matches last .advance) then return true
  let mut s := target
  let mut progress := RunProgress.start s.cursor s.stack
  repeat
    let some pos := s.cursor | return false
    let some next := transition p s .advance | return false
    let some more := progress.step pos s.stack .advance next.cursor false | return false
    progress := more
    if sites.any (·.matches s .advance) then return true
    s := next
  return false

/-- The cited school choice must open the invitation itself. Being on a
successful run with another choice that sets the flag is insufficient. -/
private def invitesWithMei (p : Program) (c : Catalog) (via : Guide.Ref) (visits : MenuVisits) :
    Bool := Id.run do
  let mut history := visits
  for (s, i) in visits do
    history := history.tail
    if matchesCard c via.nodeId s (.choose i) {current := history} &&
        changesEffect p s i (.increment 21) true then return true
  return false

/-- Give each independent witness its own search key. The positive
contribution and the other arms cannot retire this work. -/
private def bypassTask (p : Program) (claim : OptionGroupClaim) (event : String)
    (via : Guide.Ref) (arm : Nat) (plans : List (List Observation))
    (hits : Corpus → Array Hit) (accepts : Certificate → Bool) : Task :=
  let id := claim.eventKey event
  { key := ("optionGroupBypass", s!"{id}/{via.nodeId}/{arm}")
    reportKey := ("optionGroupRole", id)
    plans, accepts, indexed := some hits
    covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts }

private def contrast (p : Program) (pos : Cursor) (i : Nat) (effect : EventEffect) (want : Bool) :=
  ChoiceImpact.checkGrant p pos i effect want && ChoiceImpact.checkNoGrant p pos i effect want

private def bypassEffect (p : Program) (c : Catalog) (via : Guide.Ref) (slot : Nat) :=
  (sitesFor c via.nodeId).any fun z =>
    match z.site.action with
    | some (.choose i) => contrast p z.site.cursor i (.increment slot) true
    | _ => false

/-- A school choice is matched against the save loaded by this ceremony.
For a disjunction search for each arm separately, even if another arm
already has a complete ceremony. -/
private def graduationBypassTasks (p : Program) (c : Catalog)
    (claim : OptionGroupClaim) (via : Guide.Ref) : R (Array Task) := do
  let some node := c.nodes[via.nodeId]? | throw "unknown school bypass"
  let (guest, branches) ← match claim.group.graduationGuest, node.conditionFormula with
    | some .misae, none =>
      unless bypassEffect p c via 21 do throw "expected the school invitation with Mei"
      pure (Guide.GraduationEffect.meiAndMisae, #[Guide.ConditionFormula.picked via])
    | some .koukoStory, some (.any arms) =>
      -- Check the actual school invitation guard, independently of the
      -- selected condition's formula and the later appearance at Graduation.
      unless arms.size >= 2 && (sitesFor c via.nodeId).any (fun site =>
        ChoiceImpact.invitation p site.site.cursor) do
        throw "expected both branches of the school invitation guard"
      pure (.koukoSchool, arms)
    | _, _ => throw "unsupported Graduation bypass"
  let required := (companionCard guest).toList
  let plans ← objectives c (graduationStart :: required ++ [guest.card])
  let hits := fun (db : Corpus) => db.jumps[(graduationStart, guest.card)]?.getD #[]
  let mut tasks := #[]
  for (arm, i) in branches.zipWithIndex do
    let accepts := fun (cert : Certificate) => Id.run do
      unless validProfile p cert.names && Epoch.sameRun.permits cert.actions do return false
      let some start := replayStart p cert.names cert.history false | return false
      let some school := start.choices.loaded | return false
      let visits := if guest == .koukoSchool then start.choices.current else school
      if selectedInOrder c claim.group.choices visits then return false
      unless matchesCard c graduationStart start.state .advance start.choices &&
          checkOptionGroupRun p c #[guest.card] (fun _ _ => true) required
            start.state start.choices cert.actions cert.target &&
          (Graduation.outcomeProof p c guest true {} {} start.state true).isSome do return false
      if guest == .meiAndMisae then return invitesWithMei p c via school
      let some facts := formulaHistory p c arm cert.names cert.history start.state start.choices 0
        | return false
      return evalFormula {loaded := facts.loaded} arm
    tasks := tasks.push (bypassTask p claim "Graduation" via i plans hits accepts)
  return tasks

/-- A recorded combo provides a continuation. Replay the cited earlier
option and exclude the original ordered sequence up to the actual write. -/
private def comboBypass (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (viaSites : Array CardSite) (cert : Certificate) : Bool := Id.run do
  if viaSites.isEmpty then return false
  unless validProfile p cert.names && Epoch.sameRun.permits cert.actions do return false
  let some stop := replayStart p cert.names (cert.history ++ cert.actions) false | return false
  unless stop.state == cert.target do return false
  let sites := EventNecessity.sites p c "64HIT"
  let mut prior := stop.choices.current
  for (before, _) in stop.choices.current do
    prior := prior.tail
    let some pos := before.cursor | continue
    let mem : Choices := {current := prior}
    for site in viaSites do
      let some (.choose answer) := site.site.action | continue
      let a := Action.choose answer
      unless site.matches before a mem && changesEffect p before answer (.increment 500) true do continue
      let some fromVia := transition p before a | continue
      let mut suffix : InputTape := {}
      for (atPos, act) in stop.inputs do
        if atPos == pos then break
        suffix := suffix.insert atPos (#[act] ++ suffix[atPos]?.getD #[])
      let tape := completeTape p fromVia suffix
      let mut counts : VisitCounts := {}
      let mut state := fromVia
      let mut choices := recordChoice p mem before a
      let mut progress := RunProgress.start state.cursor state.stack
      repeat
        let some here := state.cursor | break
        let room := sites.foldl (fun n site => PackedReplay.before here site.cursor n) (p.narrationRoom here)
        if room > 0 then
          state := state.afterNarrations here room
          progress := progress.skip room
          continue
        let some (answer, next) := inputAt p tape counts here | break
        let mut act := answer
        if let .choose orig := answer then
          if matchesCard c claim.group.choices[0]!.choiceRef.nodeId state answer choices then
            let some (.menu _ opts) := (p.fetch here).map Instr.op | break
            act := .choose ((orig + 1) % opts.size)
        let some after := transition p state act | break
        let some more := progress.input here state.stack act after.cursor tape counts | break
        progress := more
        if sites.any (·.matches state act) && !selectedInOrder c claim.group.choices choices.current then
          return true
        choices := recordChoice p choices state act
        counts := next
        state := after
  return false

private def bypassTasks (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (event : String) (via : Guide.Ref) : R (Array Task) := do
  if c.sectionsByNode[via.nodeId]? != some via.sectionId then throw "invalid bypass section"
  if event == "Graduation" then return ← graduationBypassTasks p c claim via
  unless event == "64HIT" do throw "unsupported event bypass"
  unless bypassEffect p c via 500 do throw "expected the combo prerequisite"
  let some first := claim.group.choices[0]? | throw "empty combo path"
  let starts ← objectives c [via.nodeId]
  let plans := starts.flatMap fun path =>
    (EventNecessity.sites p c event).toList.map fun site => path ++ [site]
  -- Keep positive traces as potential donors, but search directly from
  -- the bypass when no recorded continuation completes the combo.
  let hits := fun (db : Corpus) => (EventNecessity.targets event).flatMap fun dst =>
    (db.jumps[(via.nodeId, dst)]?.getD #[]) ++
      (db.jumps[(first.choiceRef.nodeId, dst)]?.getD #[])
  let viaSites := sitesFor c via.nodeId
  return #[bypassTask p claim event via 0 plans hits (comboBypass p c claim viaSites)]

def eventRoleFindings (p : Program) (graph : Solver.Graph) (c : Catalog)
    (ch : Guide.Section) (proved : Proved) (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  for claim in optionGroupClaims ch do
    let mut seen : Std.HashSet String := {}
    let mut roles := claim.group.eventRoles.getD #[]
    if claim.group.graduationGuest == some .schoolTransfer then
      roles := roles.push ⟨"schoolTransfer", "required", none⟩
    for r in roles do
      let school := r.event == "schoolTransfer"
      let event := if school then "Graduation" else r.event
      let key := claim.eventKey event
      let active := (Guide.eventMarkNames.zip claim.group.events).any fun (k, v) => k == event && v
      let alt := r.role == "alternative"
      let supported := if alt then event == "Graduation" || event == "64HIT"
        else if event == "Graduation" then
          claim.group.graduationGuest == some (if school then .schoolTransfer else .tomoyo)
        else !(EventNecessity.targets event).isEmpty
      if !active || !supported || seen.contains event || alt != r.bypass.isSome ||
          !["required","requiredIfVisited","alternative"].contains r.role then
        rows := rows.push (finding "optionGroupRole" key "ERROR" "invalid event role" none)
        continue
      seen := seen.insert event
      let evidence := do
        let some h := proved[("optionGroup", key)]? | throw "no positive completion witness"
        if let some via := r.bypass then
          let tasks ← bypassTasks p c claim event via
          let mut stop := h.stop
          for task in tasks do
            let some witness := proved[task.key]? | throw s!"missing independent replay {task.key.2}"
            stop := witness.stop
          pure stop
        else
          if certify && !EventNecessity.check p graph c claim.group.choices r.event (r.role == "requiredIfVisited") then
            throw "a bypass remains possible in the VM analysis"
          pure h.stop
      let scope := if school then "School Life transfer" else if event == "Graduation" && !alt then
          "Tomoyo's recruitment for Graduation" else event
      let proof := if alt then "a separate bypass replay" else "VM path exclusion"
      rows := rows.push (result "optionGroupRole" key evidence
        s!"checked {r.role} for {scope} by positive replay and {proof}")
  return rows

/-- Check all mapped effects, including intermediate choices, independently
of any contribution witness. Ownership and unsupported event labels retain
their separate checks. A mutated VM cannot change the reference menu line. -/
private def invalidContrast (p : Program) (c : Catalog) (claim : OptionGroupClaim)
    (targets : Array String) : Bool :=
  ownsChoices c claim && claim.group.choices.any fun choice =>
    let sites := sitesFor c choice.choiceRef.nodeId
    sites.isEmpty || sites.any fun g => Id.run do
      let pos := g.site.cursor
      let some (.choose i) := g.site.action | return true
      let some ins := Generated.program.fetch pos | return true
      let some (effect,want) := eventEffect targets pos.scene ins.line i | return false
      return p.fetch pos != some ins || !contrast p pos i effect want

def optionGroupTasks (p : Program) (c : Catalog) (ch : Guide.Section) : Array Task := Id.run do
  let mut work := #[]
  for claim in optionGroupClaims ch do
    unless validGroupStyles claim.group.choices && validGroupEvents claim.group.events do continue
    let choiceIds := claim.group.choices.toList.map (·.choiceRef.nodeId)
    let some firstChoice := choiceIds.head? | continue
    for (ei, active) in claim.group.events.toList.enum do
      unless active do continue
      let some evName := Guide.eventMarkNames[ei]? | continue
      for role in claim.group.eventRoles.getD #[] do
        if role.event != evName || role.role != "alternative" then continue
        let some via := role.bypass | continue
        if let .ok tasks := bypassTasks p c claim evName via then work := work ++ tasks
      if evName == "Graduation" then
        if let some guest := claim.group.graduationGuest then
          work := work.push (graduationTask p c claim guest)
        continue
      let targets := eventTargets evName
      if targets.isEmpty then continue
      if invalidContrast p c claim targets || refuteContributions p c targets choiceIds then continue
      let required := (claim.group.eventRoles.getD #[]).any (·.event == evName)
      let milestones := if required then EventNecessity.targets evName else targets
      let plans := if required && evName == "64HIT" then
          ((objectives c choiceIds).toOption.getD []).flatMap fun path =>
            (EventNecessity.sites p c evName).toList.map fun site => path ++ [site]
        else milestones.toList.flatMap fun dst => (objectives c (choiceIds ++ [dst])).toOption.getD []
      if plans.isEmpty then continue
      let hits := fun (db : Corpus) => milestones.flatMap fun dst => db.jumps[(firstChoice, dst)]?.getD #[]
      let owned := ownsChoices c claim && subjectMatches p c claim.group evName
      let acceptsFrom := fun names start actions target =>
        owned && checkOptionGroupFrom p c claim.group.choices targets names start actions target &&
        (!required || completionWitness p c claim evName start actions target)
      let accepts := fun (cert : Certificate) =>
        (replayStart p cert.names cert.history false).any fun start =>
          acceptsFrom cert.names start cert.actions cert.target
      work := work.push {
        key := ("optionGroup", claim.eventKey evName)
        plans, accepts
        acceptsFrom := some acceptsFrom
        indexed := some hits
        covered := fun db => (hits db).any fun hit => ((extract db p hit).toOption.any accepts)
        titleStateOnly := !(choiceIds.toArray ++ targets).any (fun id =>
          (sitesFor c id).any (·.fromSave)) }
  return work

def optionGroupFindings (p : Program) (c : Catalog) (ch : Guide.Section) (proved : Proved)
    (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  let ceremonyOK := Thunk.mk fun _ => Graduation.check p c
  for claim in optionGroupClaims ch do
    let groupKey := s!"{claim.nodeId}/{claim.groupIndex}"
    let graduation := (Guide.eventMarkNames.zip claim.group.events).any fun (name, v) =>
      name == "Graduation" && v
    if !validGroupStyles claim.group.choices then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "invalid choice style sequence in optionGroup" none)
    else if !validGroupEvents claim.group.events then
      rows := rows.push (finding "optionGroup" groupKey "ERROR"
        "optionGroup must have 8 event flags with at least one active" none)
    else
      if graduation != claim.group.graduationGuest.isSome then
        rows := rows.push (finding "optionGroup" groupKey "ERROR" "missing or extraneous Graduation effect" none)
      for (ei, active) in claim.group.events.toList.enum do
        unless active do continue
        let some evName := Guide.eventMarkNames[ei]? | continue
        let k := claim.eventKey evName
        if (eventTargets evName).isEmpty then
          rows := rows.push (finding "optionGroup" k "ERROR" "unknown event mark" none)
        else
          if certify && evName == "Graduation" && !ceremonyOK.get then
            rows := rows.push (finding "optionGroup" k "ERROR"
              "the graduation roster disagrees with the ceremony or its saved flags" none)
            continue
          if certify && evName != "Graduation" && invalidContrast p c claim (eventTargets evName) then
            rows := rows.push (finding "optionGroup" k "ERROR"
              "cannot certify the event effect and its opposite before the next input" none)
            continue
          let steps := (proved[("optionGroup", k)]?).map (·.stop)
          if certify && steps.isNone && evName != "Graduation" &&
              refuteContributions p c (eventTargets evName) (claim.group.choices.toList.map (·.choiceRef.nodeId)) then
            rows := rows.push (finding "optionGroup" k "ERROR"
              "a required answer cannot produce its event effect before the next input" none)
            continue
          rows := rows.push (result "optionGroup" k
            (steps.elim (.error "no checked event-contribution witness") .ok)
            s!"checked event contribution for {evName}")
  return rows

end Clannad.Verify
