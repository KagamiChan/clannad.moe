import Clannad.PackedReplay

namespace Clannad

/-- A source observation records the instruction actually executed and, for a choice,
the selected action. A state at the same line before interrupting does not count. -/
structure Observation where
  cursor : Cursor
  action : Option Action := none
  branch : Option (Expr × Bool) := none
  scope : Option (Expr × Bool) := none
  stage : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Observation.matches (o : Observation) (s : State) (a : Action) : Bool :=
  s.cursor == some o.cursor && a != .interrupt && o.action.all (· == a) &&
    o.branch.all (fun (e,taken) => (e.eval s.regs != 0) == taken) &&
    o.scope.all (fun (e,taken) => (e.eval s.regs != 0) == taken)

@[inline] def Observation.matchesArr (o : Observation) (as : ArrState) (a : Action) : Bool :=
  as.cursor == some o.cursor && a != .interrupt && o.action.all (· == a) &&
    o.branch.all (fun (e,taken) => (as.regs.eval e != 0) == taken) &&
    o.scope.all (fun (e,taken) => (as.regs.eval e != 0) == taken)

theorem Observation.matchesArr_eq (o : Observation) {as : ArrState} (h : as.Inv) (a : Action) :
    o.matchesArr as a = o.matches as.toState a := by
  obtain ⟨rows, hinv⟩ := h
  simp only [Observation.matchesArr, Observation.matches, ArrState.toState,
    ArrStore.toStore_eq hinv, ArrStore.eval_eq hinv]

/-- Positive claims are about ordered observations on one execution from a fresh title. -/
inductive Visits (p : Program) : State → List Observation → State → Prop where
  | done {s : State} : Visits p s [] s
  | skip {s : State} {a : Action} {t : State} {os : List Observation} {u : State} :
      transition p s a = some t → Visits p t os u → Visits p s os u
  | hit {o : Observation} {s : State} {a : Action} {t : State} {os : List Observation} {u : State} :
      o.matches s a = true → transition p s a = some t →
      Visits p t os u → Visits p s (o :: os) u

def observe (s : State) (a : Action) : List Observation → List Observation
  | [] => []
  | o :: rest => if o.matches s a then rest else o :: rest

def replayVisits (p : Program) (s : State) (os : List Observation) :
    List Action → Option (State × List Observation)
  | [] => some (s,os)
  | a :: rest => do
    let t ← transition p s a
    replayVisits p t (observe s a os) rest

private def observationRoom (pos : Cursor) (goals : List Observation) (room : Nat) :=
  match goals with
  | [] => room
  | goal :: _ => PackedReplay.before pos goal.cursor room

private def observeArr (as : ArrState) (a : Action) : List Observation → List Observation
  | [] => []
  | o :: rest => if o.matchesArr as a then rest else o :: rest

private theorem observeArr_eq {as : ArrState} (h : as.Inv) (a : Action) (os : List Observation) :
    observeArr as a os = observe as.toState a os := by
  cases os with
  | nil => rfl
  | cons o rest => simp only [observeArr, observe, Observation.matchesArr_eq o h a]

private def replayVisitsPacked (p : Program) :=
  PackedReplay.trackArr p observationRoom (fun as os a => observeArr as a os)

@[csimp] theorem replayVisits_eq_packed : replayVisits = replayVisitsPacked := by
  funext p s os xs
  apply Eq.symm
  apply PackedReplay.trackArr_eq (update := fun s os a => observe s a os) (replayVisits p)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ os a h => observeArr_eq h a os)
  · intro pos goals n; cases goals with
    | nil => exact Nat.le_refl _
    | cons => exact PackedReplay.before_le
  · intro s goals pos i h; cases goals with
    | nil => rfl
    | cons o tail =>
      have ne : (⟨pos.scene,pos.pc+i⟩ : Cursor) ≠ o.cursor := PackedReplay.before_ne h
      have hne : (some (⟨pos.scene, pos.pc + i⟩ : Cursor) == some o.cursor) = false :=
        beq_eq_false_iff_ne.mpr (fun heq => ne (Option.some.inj heq))
      simp only [observe, Observation.matches, State.afterNarrations, hne,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]

-- Carry the exact action replay alongside the observation derivation.
private theorem visits_spec {p : Program} {s : State} {os : List Observation}
    {actions : List Action} {t : State} (h : replayVisits p s os actions = some (t,[])) :
    Visits p s os t ∧ replay p s actions = some t := by
  induction actions generalizing s os with
  | nil => cases Option.some.inj h; exact ⟨.done,rfl⟩
  | cons a rest ih =>
    simp only [replayVisits, Option.bind_eq_bind, Option.bind_eq_some] at h
    obtain ⟨u,step,run⟩ := h
    obtain ⟨tail,rep⟩ := ih run
    refine ⟨?_, by rw [replay,step]; exact rep⟩
    cases os with
    | nil => exact .skip step tail
    | cons o more =>
      by_cases hit : o.matches s a = true
      · exact .hit hit step (by simpa only [observe,hit,↓reduceIte] using tail)
      · exact .skip step (by simpa only [observe,hit,↓reduceIte] using tail)

theorem replayVisits_sound {p : Program} {s : State} {os : List Observation}
    {actions : List Action} {t : State} (h : replayVisits p s os actions = some (t,[])) :
    Visits p s os t := (visits_spec h).1

/-- An empty observation list stays empty, so it cannot constrain the replay. -/
theorem replayVisits_nil (p : Program) (s : State) (actions : List Action) :
    replayVisits p s [] actions = (replay p s actions).map (fun t => (t,[])) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases e : transition p s a with
    | none => simp only [replayVisits, replay, e, Option.bind_eq_bind, Option.none_bind, Option.map_none']
    | some u => simp only [replayVisits, replay, e, Option.bind_eq_bind, Option.some_bind, observe, ih]


structure Certificate where
  names : NameMode := .steamDefault
  history : List Action := []
  actions : List Action
  target : State

def validProfile (p : Program) : NameMode → Bool
  | .steamDefault => true
  | .custom i => i < p.nameProfiles.size

inductive Epoch where
  | sameRun | acrossRuns
  deriving DecidableEq, Repr, Inhabited

def Epoch.permits (epoch : Epoch) (actions : List Action) : Bool :=
  epoch == .acrossRuns || actions.all (fun a => !(a matches .enter _))

def checkCertificate (p : Program) (os : List Observation) (c : Certificate) (epoch := Epoch.sameRun) : Bool :=
  match replay p {names := c.names} c.history with
  | none => false
  | some start => validProfile p c.names && epoch.permits c.actions &&
    checkWitness p ⟨start,c.actions,c.target⟩ && decide (replayVisits p start os c.actions = some (c.target,[]))

theorem checkCertificate_sound {p : Program} {os : List Observation} {c : Certificate} {epoch : Epoch}
    (ok : checkCertificate p os c epoch = true) :
    validProfile p c.names = true ∧ epoch.permits c.actions = true ∧
    ∃ start, Reachable p {names := c.names} start ∧ Reachable p start c.target ∧
      Visits p start os c.target ∧ replayVisits p start os c.actions = some (c.target,[]) := by
  cases h : replay p {names := c.names} c.history with
  | none => simp only [checkCertificate, h] at ok; contradiction
  | some start =>
    simp only [checkCertificate, h, Id.run, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1, ok.1.1.2, start, replay_sound h,
      checkWitness_sound p _ ok.1.2, replayVisits_sound ok.2, ok.2⟩

/-- The visited replay already determines the endpoint, so the separate witness
replay is redundant. This version executes the actions only once. -/
private def checkCertificateOnce (p : Program) (os : List Observation) (c : Certificate)
    (epoch := Epoch.sameRun) : Bool :=
  match replay p {names := c.names} c.history with
  | none => false
  | some start => validProfile p c.names && epoch.permits c.actions &&
    decide (replayVisits p start os c.actions = some (c.target,[]))

@[csimp] theorem checkCertificate_eq_once : @checkCertificate = @checkCertificateOnce := by
  funext p os c epoch
  cases hist : replay p {names := c.names} c.history with
  | none => simp only [checkCertificate, checkCertificateOnce, hist]
  | some start =>
    by_cases vis : replayVisits p start os c.actions = some (c.target,[])
    · have run := (visits_spec vis).2
      simp only [checkCertificate, checkCertificateOnce, hist, vis, checkWitness, run,
        decide_true, Bool.and_true]
    · simp only [checkCertificate, checkCertificateOnce, hist, vis, decide_false, Bool.and_false]

theorem checkCertificate_of_once {p : Program} {os : List Observation} {c : Certificate}
    {epoch : Epoch} {start : State}
    (hist : replay p {names := c.names} c.history = some start)
    (prof : validProfile p c.names = true) (ep : epoch.permits c.actions = true)
    (vis : replayVisits p start os c.actions = some (c.target,[])) :
    checkCertificate p os c epoch = true := by
  rw [checkCertificate_eq_once]
  simp [checkCertificateOnce, hist, prof, ep, vis]

/-- At a selection or test, the guide first presents the question, then its outcome. -/
def Observation.order (o : Observation) : Nat :=
  2 * o.stage + (if o.branch.isSome || (o.action matches some (.choose _)) then 1 else 0)

def clearLayer (cards : List Observation) (s : State) (a : Action)
    (inside : Nat → Bool) : Bool :=
  !cards.any fun o => inside o.order && o.matches s a

/-- The target is the next observed card after leaving the source. Hidden game
instructions may intervene. The endpoints can share one transition (menu/option). -/
inductive NextCard (p : Program) (cards : List Observation) (dst : Observation) :
    State → State → Prop where
  | hit {s : State} {a : Action} {t : State} :
      dst.matches s a = true → clearLayer cards s a (· < dst.order) = true →
      transition p s a = some t → NextCard p cards dst s t
  | skip {s : State} {a : Action} {t u : State} :
      (∀ o ∈ cards, o.matches s a = false) → transition p s a = some t →
      NextCard p cards dst t u → NextCard p cards dst s u

def untilCard (p : Program) (cards : List Observation) (dst : Observation) (s : State) :
    List Action → Option State
  | [] => none
  | [a] => if dst.matches s a && clearLayer cards s a (· < dst.order) then transition p s a else none
  | a :: b :: more => do
    guard (!cards.any (·.matches s a))
    untilCard p cards dst (← transition p s a) (b :: more)

private abbrev Buckets := Std.HashMap Cursor (Array Observation)
private def addCard (m : Buckets) (o : Observation) :=
  m.insert o.cursor ((m[o.cursor]?.getD #[]).push o)

private theorem bucket_mem (cards : List Observation) (m : Buckets) (pos : Cursor) (o : Observation) :
    o ∈ ((cards.foldl addCard m)[pos]?.getD #[]) ↔
      o ∈ (m[pos]?.getD #[]) ∨ (o ∈ cards ∧ o.cursor = pos) := by
  induction cards generalizing m with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, or_false]
  | cons a cards ih =>
    rw [List.foldl_cons, ih]
    by_cases h : a.cursor = pos
    · simp only [addCard, Std.HashMap.getElem?_insert, h, beq_self_eq_true, ↓reduceIte,
        Option.getD_some, Array.mem_push, List.mem_cons]
      by_cases eq : o = a
      · subst eq; simp only [h, and_self, or_true, true_or]
      · simp only [eq, or_false, false_or]
    · simp only [addCard, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr h,
        Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      by_cases eq : o = a
      · subst eq; simp only [h, and_false, or_false]
      · simp only [eq, false_or]

private def bucketAny (os : Array Observation) (s : State) (a : Action) (inside : Observation → Bool) :=
  os.any fun o => inside o && o.matches s a

private def matchesAt (m : Buckets) (s : State) (a : Action) (inside : Observation → Bool) :=
  bucketAny ((s.cursor.bind (m[·]?)).getD #[]) s a inside

private theorem matchesAt_eq (cards : List Observation) (s : State) (a : Action) (inside : Observation → Bool) :
    matchesAt (cards.foldl addCard {}) s a inside = cards.any (fun o => inside o && o.matches s a) := by
  unfold matchesAt
  cases pos : s.cursor with
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.none_bind, Option.getD_none, bucketAny, Array.any_eq_true',
      Array.not_mem_empty, false_and, exists_false, List.any_eq_true, Observation.matches, pos]
    constructor
    · exact False.elim
    · rintro ⟨o, _, h⟩
      have hne : (none == some o.cursor) = false := rfl
      simp only [hne, Bool.false_and, Bool.and_false, Bool.false_eq_true] at h
  | some pc =>
    change bucketAny ((cards.foldl addCard ({} : Buckets))[pc]?.getD #[]) s a inside = _
    apply Bool.eq_iff_iff.mpr
    simp only [pos, Option.some_bind, bucketAny, Array.any_eq_true', List.any_eq_true,
      Bool.and_eq_true, bucket_mem]
    constructor
    · rintro ⟨o,old | ⟨mem,_⟩,hit⟩
      · simp only [Std.HashMap.getElem?_emptyc, Option.getD_none, Array.not_mem_empty] at old
      · exact ⟨o,mem,hit⟩
    · rintro ⟨o,mem,inside,hit⟩
      have site : pc = o.cursor := by
        by_cases h : pc = o.cursor
        · exact h
        · have hne : (some pc == some o.cursor) = false :=
            beq_eq_false_iff_ne.mpr (fun heq => h (Option.some.inj heq))
          simp only [Observation.matches, pos, hne, Bool.false_and, Bool.false_eq_true] at hit
      exact ⟨o,Or.inr ⟨mem,site.symm⟩,inside,hit⟩


private def bucketAnyArr (os : Array Observation) (as : ArrState) (a : Action) (inside : Observation → Bool) :=
  os.any fun o => inside o && o.matchesArr as a

private def matchesAtArr (m : Buckets) (as : ArrState) (a : Action) (inside : Observation → Bool) :=
  bucketAnyArr ((as.cursor.bind (m[·]?)).getD #[]) as a inside

private theorem matchesAtArr_eq (m : Buckets) {as : ArrState} (h : as.Inv) (a : Action)
    (inside : Observation → Bool) :
    matchesAtArr m as a inside = matchesAt m as.toState a inside := by
  unfold matchesAtArr matchesAt bucketAnyArr bucketAny
  have hfn : (fun o : Observation => inside o && o.matchesArr as a) =
      (fun o : Observation => inside o && o.matches as.toState a) := by
    funext o; rw [Observation.matchesArr_eq o h a]
  rw [hfn]
  rfl

private def untilCardPacked (p : Program) (cards : List Observation) (dst : Observation) (s : State) :=
  let pcs := PackedReplay.orderedCursors (cards.map (·.cursor))
  let buckets := cards.foldl addCard {}
  PackedReplay.runArr p true (fun pos _ room => PackedReplay.indexedRoom pcs pos room)
    (fun as _ a => do
      guard (!matchesAtArr buckets as a (fun _ => true))
      return (← transitionArr p as a, ()))
    (fun _ _ => none) (fun as _ a =>
      if dst.matchesArr as a && !matchesAtArr buckets as a (fun o => o.order < dst.order) then
        (transitionArr p as a).map ArrState.toState
      else none) s ()

@[csimp] theorem untilCard_eq_packed : untilCard = untilCardPacked := by
  funext p cards dst s xs
  unfold untilCardPacked
  apply Eq.symm
  let buckets := cards.foldl addCard {}
  apply PackedReplay.runArr_eq
    (step := fun s (_ : Unit) a => do
      guard (!cards.any (·.matches s a))
      return (← transition p s a, ()))
    (empty := fun _ _ => none)
    (last := fun s _ a =>
      if dst.matches s a && clearLayer cards s a (· < dst.order) then transition p s a else none)
    (fun s (_ : Unit) => untilCard p cards dst s) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro s _ a b rest
    cases hit : cards.any (·.matches s a) <;> cases st : transition p s a <;>
      simp only [untilCard, hit, st, guard, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Option.bind_eq_bind, Option.some_bind, Option.none_bind, Option.pure_def,
        failure]
  · intro _ _ _; rfl
  · intro as _ a hinv
    rw [Observation.matchesArr_eq dst hinv a, matchesAtArr_eq buckets hinv a, matchesAt_eq]
    have ht := transitionArr_spec p hinv a
    simp only [clearLayer]
    split
    · cases hta : transitionArr p as a with
      | none => rw [hta] at ht; simp [ht]
      | some u => rw [hta] at ht; simp [ht.2]
    · rfl
  · intro as _ a hinv
    rw [matchesAtArr_eq buckets hinv a, matchesAt_eq]
    simp only [Bool.true_and, guard, Option.bind_eq_bind, Option.pure_def]
    cases hit : cards.any (·.matches as.toState a)
    · simp only [Bool.not_false, ↓reduceIte, Option.some_bind]
      have ht := transitionArr_spec p hinv a
      cases hta : transitionArr p as a with
      | none => rw [hta] at ht; simp [ht]
      | some u => rw [hta] at ht; exact ⟨ht.1, by simp [ht.2]⟩
    · simp [failure]
  · intro s _ pos i h tail terminal
    obtain ⟨room,clear⟩ := PackedReplay.indexedRoom_clear h
    have miss : cards.any (·.matches (s.afterNarrations pos i) .advance) = false := by
      apply List.any_eq_false.mpr
      intro o mem
      have ne : (⟨pos.scene,pos.pc+i⟩ : Cursor) ≠ o.cursor := clear o.cursor (List.mem_map.mpr ⟨o, mem, rfl⟩)
      have hne : (some (⟨pos.scene, pos.pc + i⟩ : Cursor) == some o.cursor) = false :=
        beq_eq_false_iff_ne.mpr (fun heq => ne (Option.some.inj heq))
      simp only [Observation.matches, State.afterNarrations, hne, Bool.false_and,
        Bool.false_eq_true, not_false_eq_true]
    cases tail with
    | nil => exact (terminal rfl rfl).elim
    | cons b rest => simp only [untilCard.eq_3,miss,PackedReplay.advance p s room]; rfl

/-- Successful Option guards expose the checked proposition. -/
theorem replay_guard {q : Prop} [Decidable q] {u : Unit} :
    (guard q : Option Unit) = some u ↔ q := by
  cases u; by_cases h : q <;> simp [guard,h,failure]

private theorem untilCard_spec {p : Program} {cards : List Observation} {dst : Observation}
    {s : State} {actions : List Action} {t : State}
    (ok : untilCard p cards dst s actions = some t) : NextCard p cards dst s t ∧ replay p s actions = some t := by
  induction actions generalizing s with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [untilCard] at ok
      split at ok
      · rename_i pair
        obtain ⟨hit,clear⟩ := Bool.and_eq_true_iff.mp pair
        exact ⟨.hit hit clear ok, by rw [replay,ok]; rfl⟩
      · contradiction
    | cons b more =>
      simp only [untilCard,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Bool.not_eq_true'] at ok
      obtain ⟨_,miss,u,step,run⟩ := ok
      obtain ⟨tail,rep⟩ := ih run
      exact ⟨.skip (fun o ho => Bool.eq_false_iff.mpr (List.any_eq_false.mp miss o ho)) step tail,
        by rw [replay,step]; exact rep⟩

theorem untilCard_sound {p : Program} {cards : List Observation} {dst : Observation}
    {s : State} {actions : List Action} {t : State}
    (ok : untilCard p cards dst s actions = some t) : NextCard p cards dst s t := (untilCard_spec ok).1

inductive Direct (p : Program) (cards : List Observation) (src dst : Observation) :
    State → State → Prop where
  | together {s : State} {a : Action} {t : State} :
      src.matches s a = true → dst.matches s a = true → src.order < dst.order →
      clearLayer cards s a (fun n => src.order < n && n < dst.order) = true →
      transition p s a = some t → Direct p cards src dst s t
  | separate {s : State} {a : Action} {u t : State} :
      src.matches s a = true → clearLayer cards s a (src.order < ·) = true →
      transition p s a = some u →
      NextCard p cards dst u t → Direct p cards src dst s t

def directRun (p : Program) (cards : List Observation) (src dst : Observation)
    (start : State) : List Action → Option State
  | [] => none
  | a :: rest => do
    guard (src.matches start a)
    let next ← transition p start a
    if rest.isEmpty then
      guard (dst.matches start a && src.order < dst.order &&
        clearLayer cards start a (fun n => src.order < n && n < dst.order))
      return next
    guard (clearLayer cards start a (src.order < ·))
    untilCard p cards dst next rest

private theorem directRun_spec {p : Program} {cards : List Observation} {src dst : Observation}
    {s : State} {actions : List Action} {t : State}
    (ok : directRun p cards src dst s actions = some t) : Direct p cards src dst s t ∧ replay p s actions = some t := by
  cases actions with
  | nil => contradiction
  | cons a rest =>
    simp only [directRun,Option.bind_eq_bind,Option.bind_eq_some,replay_guard] at ok
    obtain ⟨_,first,u,step,run⟩ := ok
    rw [replay,step,Option.some_bind]
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil,↓reduceIte,Option.bind_eq_some,replay_guard,Bool.and_eq_true,decide_eq_true_eq,
        Option.pure_def,Option.some.injEq] at run
      obtain ⟨_,⟨⟨hit,lt⟩,clear⟩,rfl⟩ := run
      exact ⟨.together first hit lt clear step,rfl⟩
    | cons b more =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,Option.bind_eq_some,replay_guard] at run
      obtain ⟨_,_,_,clear,tailRun⟩ := run
      obtain ⟨tail,rep⟩ := untilCard_spec tailRun
      exact ⟨.separate first clear step tail,rep⟩

theorem directRun_sound {p : Program} {cards : List Observation} {src dst : Observation}
    {s : State} {actions : List Action} {t : State}
    (ok : directRun p cards src dst s actions = some t) : Direct p cards src dst s t := (directRun_spec ok).1

def checkDirect (p : Program) (cards : List Observation) (src dst : Observation)
    (c : Certificate) (epoch := Epoch.sameRun) : Bool :=
  checkCertificate p [] c epoch && ((replay p {names := c.names} c.history).bind
    (fun s => directRun p cards src dst s c.actions)) == some c.target

/-- Any specialized checker that already replays the certificate history and
actions to the target eliminates the redundant `checkCertificate p []` pass. -/
theorem checkCertificate_and_eq (p : Program) (cert : Certificate) (epoch : Epoch)
    (run : Option State)
    (replays : run = some cert.target →
      ∃ s, replay p {names := cert.names} cert.history = some s ∧
        replay p s cert.actions = some cert.target) :
    (checkCertificate p [] cert epoch && (run == some cert.target)) =
      (validProfile p cert.names && epoch.permits cert.actions && (run == some cert.target)) := by
  by_cases hit : run = some cert.target
  · obtain ⟨s, hist, step⟩ := replays hit
    have vis : replayVisits p s [] cert.actions = some (cert.target, []) := by
      rw [replayVisits_nil, step]; rfl
    simp only [checkCertificate, hist, checkWitness, step, vis, hit, decide_true,
      beq_self_eq_true, Bool.and_true]
  · simp only [beq_eq_false_iff_ne.mpr hit, Bool.and_false]

/-- The direct run already replays the actions to the target, so the generic
certificate replay does not need a second traversal. -/
private def checkDirectOnce (p : Program) (cards : List Observation) (src dst : Observation)
    (c : Certificate) (epoch := Epoch.sameRun) : Bool :=
  match replay p {names := c.names} c.history with
  | none => false
  | some s => validProfile p c.names && epoch.permits c.actions &&
    decide (directRun p cards src dst s c.actions = some c.target)

@[csimp] theorem checkDirect_eq_once : @checkDirect = @checkDirectOnce := by
  funext p cards src dst cert epoch
  unfold checkDirect checkDirectOnce
  rw [checkCertificate_and_eq]
  · cases hist : replay p {names := cert.names} cert.history with
    | none =>
      have hne : (none == some cert.target) = false := rfl
      simp only [Option.none_bind, hne, Bool.and_false]
    | some s =>
      by_cases h : directRun p cards src dst s cert.actions = some cert.target
      · simp only [Option.some_bind, h, beq_self_eq_true, decide_true]
      · simp only [Option.some_bind, beq_eq_false_iff_ne.mpr h, h, decide_false]
  · intro hit
    obtain ⟨s,hist,run⟩ := Option.bind_eq_some.mp hit
    exact ⟨s,hist,(directRun_spec run).2⟩

theorem checkDirect_sound {p : Program} {cards : List Observation} {src dst : Observation}
    {cert : Certificate} {epoch : Epoch}
    (h : checkDirect p cards src dst cert epoch = true) :
    validProfile p cert.names = true ∧ epoch.permits cert.actions = true ∧
    ∃ s, Reachable p {names := cert.names} s ∧ Reachable p s cert.target ∧ Direct p cards src dst s cert.target := by
  simp only [checkDirect, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨profile,policy,_⟩ := checkCertificate_sound h.1
  obtain ⟨s,hist,run⟩ := Option.bind_eq_some.mp h.2
  obtain ⟨direct,rep⟩ := directRun_spec run
  exact ⟨profile,policy,s,replay_sound hist,replay_sound rep,direct⟩

end Clannad
