import Clannad.BatchReplay
import Clannad.Solver

namespace Clannad

abbrev MenuVisits := List (State × Nat)

structure Choices where
  current : MenuVisits := []
  saved : Option MenuVisits := none
  loaded : Option MenuVisits := none
  deriving Inhabited

/-- The declared school save/load transfer at one instruction, if any. The
archive bank keeps a copy of an `.f` school event across playthroughs. -/
def schoolTransferPair (p : Program) (pos : Cursor) (save : Bool) : Option (Slot × Slot) :=
  (p.fetch pos).bind fun ins => do
    guard (if save then pos.scene == 6514 else pos.scene == 6800)
    if save then
      let .set archive (.read school) := ins.op | none
      guard (school.bank == .f && archive.bank == .g)
      guard ((school.index == 826 && archive.index == 58 && ins.line == 733) ||
        (school.index == 833 && archive.index == 63 && ins.line == 738))
      return (school,archive)
    else
      let .set school (.read archive) := ins.op | none
      guard (school.bank == .f && archive.bank == .g)
      guard ((school.index == 826 && archive.index == 58 && ins.line == 16) ||
        (school.index == 833 && archive.index == 63 && ins.line == 21))
      return (school,archive)

/-- Last copy in each uninterrupted block of fourteen transfers. Both source
location and transfer direction are checked against the executing program. This
is the final F833/G63 copy only; `recordChoice` uses it to record the whole
school menu block once. The per-register D2 checks use `schoolTransferPair`. -/
def schoolTransfer (p : Program) (pos : Cursor) (save : Bool) : Bool :=
  let school := Slot.mk .f 833
  let archive := Slot.mk .g 63
  (if save then pos.scene == 6514 else pos.scene == 6800) &&
    (p.fetch pos).any fun ins =>
      if save then ins.line == 738 && ins.op == .set archive (.read school)
      else ins.line == 21 && ins.op == .set school (.read archive)

def recordChoice (p : Program) (mem : Choices) (s : State) (a : Action) : Choices :=
  match a,s.cursor with
  | .enter _,_ => {saved := mem.saved}
  | .choose i,some _ => {mem with current := (s,i)::mem.current}
  | .advance,some pos =>
    if schoolTransfer p pos true then {mem with saved := some mem.current}
    else if schoolTransfer p pos false then {mem with loaded := mem.saved}
    else mem
  | _,_ => mem

@[inline] def recordChoiceArr (p : Program) (mem : Choices) (as : ArrState) (a : Action) : Choices :=
  match a, as.cursor with
  | .enter _, _ => { saved := mem.saved }
  | .choose i, some _ => { mem with current := (as.toState, i) :: mem.current }
  | .advance, some pos =>
    if schoolTransfer p pos true then { mem with saved := some mem.current }
    else if schoolTransfer p pos false then { mem with loaded := mem.saved }
    else mem
  | _, _ => mem

theorem recordChoiceArr_eq (p : Program) (mem : Choices) (as : ArrState) (a : Action) :
    recordChoiceArr p mem as a = recordChoice p mem as.toState a := by
  cases a <;> cases hcur : as.cursor <;> simp [recordChoiceArr, recordChoice, ArrState.toState, hcur]

structure CardSite where
  id : String
  site : Observation
  prior : Option (Array Observation) := none
  skipped : Bool := false
  fromSave : Bool := false
  excludedChoices : Array (Array Observation) := #[]
  deriving Repr, DecidableEq, Inhabited

def lastVisit (opts : Array Observation) (mem : MenuVisits) : Option (State × Nat) :=
  mem.find? fun (prev,i) => opts.any fun o => ({o with action := none} : Observation).matches prev (.choose i)

/-- A nested question is shown only if the earlier option did not already
decide the result. Missing game mappings cannot establish an absence. -/
def allowsHistory (excluded : Array (Array Observation)) (mem : Choices) : Bool :=
  excluded.all fun opts => !opts.isEmpty && !(lastVisit opts mem.current).any fun (s,i) =>
    opts.any fun o => o.matches s (.choose i)

def CardSite.matches (card : CardSite) (s : State) (a : Action) (mem : Choices) :=
  card.site.matches s a && allowsHistory card.excludedChoices mem && card.prior.all fun opts =>
    let visits := if card.fromSave then mem.loaded else some mem.current
    visits.any fun history => match lastVisit opts history with
    | some (prev,i) => opts.any fun o => o.matches prev (.choose i)
    | none => !opts.isEmpty && card.skipped

def CardSite.matchesFast (card : CardSite) (s : Solver.FastState) (a : Action) (mem : Choices) : Bool :=
  s.matches card.site a && allowsHistory card.excludedChoices mem && card.prior.all fun opts =>
    let visits := if card.fromSave then mem.loaded else some mem.current
    visits.any fun history => match lastVisit opts history with
    | some (prev,i) => opts.any fun o => o.matches prev (.choose i)
    | none => !opts.isEmpty && card.skipped

def CardSite.matchesArr (card : CardSite) (as : ArrState) (a : Action) (mem : Choices) : Bool :=
  card.site.matchesArr as a && allowsHistory card.excludedChoices mem && card.prior.all fun opts =>
    let visits := if card.fromSave then mem.loaded else some mem.current
    visits.any fun history => match lastVisit opts history with
    | some (prev,i) => opts.any fun o => o.matches prev (.choose i)
    | none => !opts.isEmpty && card.skipped

theorem CardSite.matchesArr_eq (card : CardSite) {as : ArrState} (h : as.Inv) (a : Action) (mem : Choices) :
    card.matchesArr as a mem = card.matches as.toState a mem := by
  simp only [CardSite.matchesArr, CardSite.matches, Observation.matchesArr_eq card.site h a]

abbrev CardIndex := Std.HashMap Cursor (Array CardSite)

/-- Simultaneous cards at the same display level stay grouped. An endpoint only
identifies a single card if its history and scope resolve the whole group. -/
def layers (idx : CardIndex) (s : State) (a : Action) (mem : Choices) : List (List String) := Id.run do
  let some pos := s.cursor | return []
  let some cards := idx[pos]? | return []
  let hits := cards.toList.filter (fun card => card.matches s a mem)
  let ranks := (hits.map (·.site.order)).eraseDups.mergeSort (· ≤ ·)
  return ranks.map fun i => ((hits.filter (·.site.order == i)).map (·.id)).eraseDups

def layersArr (idx : CardIndex) (as : ArrState) (a : Action) (mem : Choices) : List (List String) := Id.run do
  let some pos := as.cursor | return []
  let some cards := idx[pos]? | return []
  let hits := cards.toList.filter (fun card => card.matchesArr as a mem)
  let ranks := (hits.map (·.site.order)).eraseDups.mergeSort (· ≤ ·)
  return ranks.map fun i => ((hits.filter (·.site.order == i)).map (·.id)).eraseDups

theorem layersArr_eq (idx : CardIndex) {as : ArrState} (h : as.Inv) (a : Action) (mem : Choices) :
    layersArr idx as a mem = layers idx as.toState a mem := by
  have hfn : (fun card : CardSite => card.matchesArr as a mem) =
      (fun card : CardSite => card.matches as.toState a mem) := by
    funext card; exact card.matchesArr_eq h a mem
  unfold layersArr layers
  rw [hfn]
  rfl

def withHistory (p : Program) (s : State) (mem : Choices) : List Action → Option (State × Choices)
  | [] => some (s,mem)
  | a::rest => do withHistory p (← transition p s a) (recordChoice p mem s a) rest

private def withHistoryPacked (p : Program) :=
  PackedReplay.trackArr p (fun _ _ room => room) (fun as m a => recordChoiceArr p m as a)

private theorem recordChoice_narration {s : State} {i : Nat} {p : Program} {pos : Cursor} {m : Choices}
    (h : i < p.narrationRoom pos) :
    recordChoice p m (s.afterNarrations pos i) .advance = m := by
  obtain ⟨line,serial,ins⟩ := PackedReplay.fetch p h
  simp only [PackedReplay.offset] at ins
  have h1 : (Op.nar (some serial) == Op.set { bank := Reg.g, index := 63 } (Expr.read { bank := Reg.f, index := 833 })) = false := rfl
  have h2 : (Op.nar (some serial) == Op.set { bank := Reg.f, index := 833 } (Expr.read { bank := Reg.g, index := 63 })) = false := rfl
  simp only [recordChoice, State.afterNarrations, schoolTransfer, ins, Option.any_some, h1, h2,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]

@[csimp] theorem withHistory_eq_packed : withHistory = withHistoryPacked := by
  funext p s m xs
  apply Eq.symm
  apply PackedReplay.trackArr_eq (update := fun s m a => recordChoice p m s a)
    (withHistory p) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun as m a _ => recordChoiceArr_eq p m as a)
    (fun _ _ _ => Nat.le_refl _)
  intro s m pos i h
  exact recordChoice_narration h

def withHistoryMoves (p : Program) (s : State) (m : Choices) (moves : Solver.Moves) :=
  PackedReplay.scanMoves p (fun u k a => recordChoice p k u a) (fun k _ => k) s m moves

private def withHistoryMovesArr (p : Program) (s : State) (m : Choices) (moves : Solver.Moves) :=
  PackedReplay.scanMovesArr p (fun u k a => recordChoiceArr p k u a) (fun k _ => k) s m moves

@[csimp] theorem withHistoryMoves_eq_arr : withHistoryMoves = withHistoryMovesArr := by
  funext p s m moves
  exact (PackedReplay.scanMovesArr_eq p
    (fun u k a => recordChoiceArr p k u a) (fun u k a => recordChoice p k u a)
    (fun k _ => k) (fun as k a _ => recordChoiceArr_eq p k as a) s m moves).symm

private theorem history_span {s : State} {n : Nat} {p : Program} {m : Choices}
    (pos : Cursor) (cur : s.cursor = some pos)
    (bound : n ≤ p.narrationRoom pos) (rest : List Action) :
    withHistory p s m (List.replicate n .advance ++ rest) =
      withHistory p (s.afterNarrations pos n) m rest := by
  induction n generalizing rest with
  | zero => simp only [List.replicate_zero, List.nil_append, State.afterNarrations_zero cur]
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,ih (by omega)]
    simp only [List.cons_append, List.nil_append, withHistory, Option.bind_eq_bind,
      PackedReplay.advance p s (by omega : n < p.narrationRoom pos), Option.some_bind,
      recordChoice_narration (by omega : n < p.narrationRoom pos)]

private theorem scanRun_history {p : Program} (s : State) (m : Choices) (a : Action) (n : Nat) (rest : List Action) :
    (PackedReplay.scanRun p (fun u k a => recordChoice p k u a) (fun k _ => k) a s m n).bind
      (fun x => withHistory p x.1 x.2 rest) = withHistory p s m (List.replicate n a ++ rest) := by
  induction n using Nat.strongRecOn generalizing s m with
  | ind n ih =>
    cases n with
    | zero => simp only [PackedReplay.scanRun, Option.some_bind, List.replicate_zero, List.nil_append]
    | succ n =>
      rw [PackedReplay.scanRun]
      split
      next posSteps =>
        cases a
        · cases cur : s.cursor with
          | none =>
            simp only [PackedReplay.runRoom, beq_self_eq_true, ↓reduceIte, cur, Option.map_none',
              Option.getD_none, Nat.min_zero, Nat.lt_irrefl] at posSteps
          | some pos =>
            let k := min (n+1) (p.narrationRoom pos)
            have hk : 0 < k := by
              simpa only [k, PackedReplay.runRoom, beq_self_eq_true, ↓reduceIte, cur,
                Option.map_some', Option.getD_some] using posSteps
            have le : k ≤ n+1 := Nat.min_le_left ..
            simp only [PackedReplay.runRoom, beq_self_eq_true, ↓reduceIte, cur, Option.map_some',
              Option.getD_some, Option.get!_some]
            refine (ih (n+1-k) (by omega) (s.afterNarrations pos k) m).trans ?_
            have splitCount : n+1 = k + (n+1-k) := by omega
            conv => rhs; rw [splitCount,← List.append_replicate_replicate,List.append_assoc]
            exact (history_span pos cur (Nat.min_le_right ..) _).symm
        all_goals
          simp only [PackedReplay.runRoom, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.min_zero,
            Nat.lt_irrefl] at posSteps
      next =>
        rw [List.replicate_succ,List.cons_append,withHistory]
        cases step : transition p s a with
        | none => rfl
        | some u => exact ih n (by omega) u (recordChoice p m s a)

theorem withHistoryMoves_eq (p : Program) (s : State) (m : Choices) (moves : Solver.Moves) :
    withHistoryMoves p s m moves = withHistory p s m (Solver.expand moves) := by
  unfold withHistoryMoves PackedReplay.scanMoves Solver.expand
  rw [List.foldl_eq_foldr_reverse]
  induction moves.reverse generalizing s m with
  | nil => rfl
  | cons run rest ih =>
    obtain ⟨a,n⟩ := run
    simp only [List.foldlM_cons,List.foldr_cons]
    change Option.bind _ _ = _
    rw [← scanRun_history]
    congr 1
    funext ⟨u,k⟩
    exact ih u k

inductive Recorded (p : Program) : State → Choices → State → Choices → Prop where
  | nil {s : State} {m : Choices} : Recorded p s m s m
  | cons {s : State} {a : Action} {u : State} {m : Choices} {t : State} {last : Choices} :
      transition p s a = some u → Recorded p u (recordChoice p m s a) t last → Recorded p s m t last

theorem withHistory_sound {p : Program} {s : State} {m : Choices} {actions : List Action}
    {t : State} {last : Choices} (h : withHistory p s m actions = some (t,last)) : Recorded p s m t last := by
  induction actions generalizing s m with
  | nil => cases Option.some.inj h; exact .nil
  | cons a rest ih =>
    cases step : transition p s a with
    | none => simp only [withHistory, step, Option.bind_eq_bind, Option.none_bind] at h; contradiction
    | some u =>
      exact .cons step (ih (by simpa only [withHistory, step, Option.bind_eq_bind, Option.some_bind] using h))

def sameStepEdge (src dst : String) : List (List String) → Bool
  | x::y::rest => (x == [src] && y == [dst]) || sameStepEdge src dst (y::rest)
  | _ => false

inductive NextMapped (p : Program) (idx : CardIndex) (dst : String) : State → Choices → State → Prop where
  | hit {s : State} {a : Action} {mem : Choices} {u : State} :
      (layers idx s a mem).head? = some [dst] → transition p s a = some u → NextMapped p idx dst s mem u
  | skip {s : State} {a : Action} {mem : Choices} {u t : State} :
      layers idx s a mem = [] → transition p s a = some u →
      NextMapped p idx dst u (recordChoice p mem s a) t → NextMapped p idx dst s mem t

def nextMapped (p : Program) (idx : CardIndex) (dst : String) (s : State) (mem : Choices) :
    List Action → Option State
  | [] => none
  | [a] => if (layers idx s a mem).head? == some [dst] then transition p s a else none
  | a::b::rest => do
    guard ((layers idx s a mem).isEmpty)
    nextMapped p idx dst (← transition p s a) (recordChoice p mem s a) (b::rest)

private def nextMappedPacked (p : Program) (idx : CardIndex) (dst : String) :=
  let pcs := PackedReplay.orderedCursors idx.keys
  PackedReplay.runArr p true (fun pos _ room => PackedReplay.indexedRoom pcs pos room)
    (fun as m a => do
      guard (layersArr idx as a m).isEmpty
      return (← transitionArr p as a, recordChoiceArr p m as a))
    (fun _ _ => none) (fun as m a =>
      if (layersArr idx as a m).head? == some [dst] then
        (transitionArr p as a).map ArrState.toState
      else none)

@[csimp] theorem nextMapped_eq_packed : nextMapped = nextMappedPacked := by
  funext p idx dst s m xs
  unfold nextMappedPacked
  apply Eq.symm
  apply PackedReplay.runArr_eq
    (step := fun s m a => do
      guard (layers idx s a m).isEmpty
      return (← transition p s a, recordChoice p m s a))
    (empty := fun _ _ => none)
    (last := fun s m a =>
      if (layers idx s a m).head? == some [dst] then transition p s a else none)
    (nextMapped p idx dst) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro s m a b rest
    cases ls : layers idx s a m <;> cases st : transition p s a <;>
      simp only [nextMapped, ls, st, guard, List.isEmpty_nil, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.some_bind,
        Option.none_bind, Option.pure_def, failure]
  · intro _ _ _; rfl
  · intro as m a hinv
    rw [layersArr_eq idx hinv a m]
    have ht := transitionArr_spec p hinv a
    split
    · cases hta : transitionArr p as a with
      | none => rw [hta] at ht; simp [ht]
      | some u => rw [hta] at ht; simp [ht.2]
    · rfl
  · intro as m a hinv
    rw [layersArr_eq idx hinv a m, recordChoiceArr_eq p m as a]
    simp only [guard, Option.bind_eq_bind, Option.pure_def]
    cases hls : (layers idx as.toState a m).isEmpty
    · simp [failure]
    · simp only [↓reduceIte, Option.some_bind]
      have ht := transitionArr_spec p hinv a
      cases hta : transitionArr p as a with
      | none => rw [hta] at ht; simp [ht]
      | some u => rw [hta] at ht; exact ⟨ht.1, by simp [ht.2]⟩
  · intro s m pos i h tail terminal
    obtain ⟨room,clear⟩ := PackedReplay.indexedRoom_clear h
    have miss : idx[PackedReplay.offset pos i]? = none :=
      Std.HashMap.getElem?_eq_none fun hmem =>
        clear _ (Std.HashMap.mem_keys.mpr hmem) rfl
    have noLayers : layers idx (s.afterNarrations pos i) .advance m = [] := by
      change idx[(⟨pos.scene,pos.pc+i⟩ : Cursor)]? = none at miss
      simp only [layers, State.afterNarrations, miss, Id.run]; rfl
    cases tail with
    | nil => exact (terminal rfl rfl).elim
    | cons b rest =>
      simp only [nextMapped.eq_3,noLayers,PackedReplay.advance p s room,recordChoice_narration room]; rfl

theorem nextMapped_sound {p : Program} {idx : CardIndex} {dst : String} {s : State}
    {mem : Choices} {acts : List Action} {t : State}
    (h : nextMapped p idx dst s mem acts = some t) : NextMapped p idx dst s mem t := by
  induction acts generalizing s mem with
  | nil => contradiction
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [nextMapped] at h
      split at h
      · exact .hit (eq_of_beq (by assumption)) h
      · contradiction
    | cons b tail =>
      cases ls : layers idx s a mem with
      | nil =>
        cases step : transition p s a with
        | none =>
          simp only [nextMapped, ls, step, guard, List.isEmpty_nil, ↓reduceIte,
            Option.bind_eq_bind, Option.pure_def, Option.some_bind, Option.none_bind] at h
          contradiction
        | some u =>
          exact .skip ls step (ih (by
            simpa only [nextMapped, ls, step, guard, List.isEmpty_nil, ↓reduceIte,
              Option.bind_eq_bind, Option.pure_def, Option.some_bind] using h))
      | cons =>
        simp only [nextMapped, ls, guard, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          failure, Option.bind_eq_bind, Option.none_bind] at h
        contradiction

inductive DirectMapped (p : Program) (idx : CardIndex) (src dst : String) : State → Choices → State → Prop where
  | together {s : State} {a : Action} {mem : Choices} {t : State} :
      sameStepEdge src dst (layers idx s a mem) = true → transition p s a = some t →
      DirectMapped p idx src dst s mem t
  | apart {s : State} {a : Action} {mem : Choices} {u t : State} :
      (layers idx s a mem).getLast? = some [src] → transition p s a = some u →
      NextMapped p idx dst u (recordChoice p mem s a) t → DirectMapped p idx src dst s mem t

def mappedSegment (p : Program) (idx : CardIndex) (src dst : String) (s : State) (mem : Choices) :
    List Action → Option State
  | [] => none
  | [a] => if sameStepEdge src dst (layers idx s a mem) then transition p s a else none
  | a::b::rest => do
    guard ((layers idx s a mem).getLast? == some [src])
    nextMapped p idx dst (← transition p s a) (recordChoice p mem s a) (b::rest)

theorem mappedSegment_sound {p : Program} {idx : CardIndex} {src dst : String} {s : State}
    {mem : Choices} {acts : List Action} {t : State}
    (h : mappedSegment p idx src dst s mem acts = some t) :
    DirectMapped p idx src dst s mem t := by
  cases acts with
  | nil => contradiction
  | cons a more =>
    cases more with
    | nil =>
      simp only [mappedSegment] at h
      split at h
      · exact .together (by assumption) h
      · contradiction
    | cons b more =>
      by_cases last : (layers idx s a mem).getLast? = some [src]
      · cases step : transition p s a with
        | none =>
          simp only [mappedSegment, last, beq_self_eq_true, step, guard, ↓reduceIte,
            Option.bind_eq_bind, Option.pure_def, Option.some_bind, Option.none_bind] at h
          contradiction
        | some u =>
          exact .apart last step (nextMapped_sound (by
            simpa only [mappedSegment, last, beq_self_eq_true, step, guard, ↓reduceIte,
              Option.bind_eq_bind, Option.pure_def, Option.some_bind] using h))
      · simp only [mappedSegment, beq_eq_false_iff_ne.mpr last, Bool.false_eq_true, guard,
          ↓reduceIte, failure, Option.bind_eq_bind, Option.none_bind] at h
        contradiction

def checkMapped (p : Program) (idx : CardIndex) (src dst : String) (cert : Certificate) :=
  checkCertificate p [] cert && ((withHistory p {names := cert.names} {} cert.history).bind
    (fun (s,m) => mappedSegment p idx src dst s m cert.actions)) == some cert.target

/-- Both parts execute the supplied actions. Check the mapped replay's endpoint
directly, retaining the profile and same-run restrictions on the certificate. -/
private def checkMappedOnce (p : Program) (idx : CardIndex) (src dst : String) (cert : Certificate) :=
  validProfile p cert.names && Epoch.sameRun.permits cert.actions &&
    ((withHistory p {names := cert.names} {} cert.history).bind
    (fun (s,m) => mappedSegment p idx src dst s m cert.actions)) == some cert.target

theorem withHistory_replay {p : Program} {s : State} {m : Choices} {acts : List Action}
    {t : State} {last : Choices} (h : withHistory p s m acts = some (t,last)) :
    replay p s acts = some t := by
  induction acts generalizing s m with
  | nil => cases Option.some.inj h; rfl
  | cons a rest ih =>
    cases step : transition p s a with
    | none => simp only [withHistory, step, Option.bind_eq_bind, Option.none_bind] at h; contradiction
    | some u =>
      simpa only [replay, step, Option.some_bind] using
        ih (by simpa only [withHistory, step, Option.bind_eq_bind, Option.some_bind] using h)

private theorem nextMapped_replay {p : Program} {idx : CardIndex} {dst : String} {s : State}
    {mem : Choices} {acts : List Action} {t : State} (h : nextMapped p idx dst s mem acts = some t) :
    replay p s acts = some t := by
  induction acts generalizing s mem with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [nextMapped] at h
      split at h
      · simpa only [replay, Option.bind_some] using h
      · contradiction
    | cons b more =>
      simp only [nextMapped, Option.bind_eq_bind, guard, Option.bind_eq_some] at h
      obtain ⟨_, hguard, u, step, tail⟩ := h
      rw [replay, step]; exact ih tail

private theorem mappedSegment_replay {p : Program} {idx : CardIndex} {src dst : String} {s : State}
    {mem : Choices} {acts : List Action} {t : State} (h : mappedSegment p idx src dst s mem acts = some t) :
    replay p s acts = some t := by
  cases acts with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [mappedSegment] at h
      split at h
      · simpa only [replay, Option.bind_some] using h
      · contradiction
    | cons b more =>
      simp only [mappedSegment, Option.bind_eq_bind, guard, Option.bind_eq_some] at h
      obtain ⟨_, hguard, u, step, tail⟩ := h
      rw [replay, step]; exact nextMapped_replay tail

@[csimp] theorem checkMapped_eq_once : checkMapped = checkMappedOnce := by
  funext p idx src dst cert
  apply checkCertificate_and_eq
  intro hit
  cases hist : withHistory p {names := cert.names} {} cert.history with
  | none =>
    simp only [hist, Option.none_bind] at hit
    exact Option.noConfusion hit
  | some pair =>
    exact ⟨pair.1, withHistory_replay hist,
      mappedSegment_replay (by simpa only [hist, Option.some_bind] using hit)⟩

theorem checkMapped_sound {p : Program} {idx : CardIndex} {src dst : String} {cert : Certificate}
    (ok : checkMapped p idx src dst cert = true) :
    validProfile p cert.names = true ∧ Epoch.sameRun.permits cert.actions = true ∧
    Reachable p {names := cert.names} cert.target ∧ ∃ s m,
    Recorded p {names := cert.names} {} s m ∧ DirectMapped p idx src dst s m cert.target := by
  simp only [checkMapped,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨profile,epoch,s,legal,suffix,_,_⟩ := checkCertificate_sound ok.1
  refine ⟨profile,epoch,legal.trans suffix,?_⟩
  cases hist : withHistory p {names := cert.names} {} cert.history with
  | none => simp only [hist, Option.none_bind] at ok; exact Option.noConfusion ok.2
  | some pair =>
    obtain ⟨t,m⟩ := pair
    exact ⟨t,m,withHistory_sound hist,mappedSegment_sound (by simpa only [hist, Option.some_bind] using ok.2)⟩

end Clannad
