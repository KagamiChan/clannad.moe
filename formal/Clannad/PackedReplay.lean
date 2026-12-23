import Clannad.Replay

namespace Clannad.PackedReplay

def offset (pos : Cursor) (i : Nat) : Cursor := {pos with pc := pos.pc+i}

theorem fetch {i : Nat} {pos : Cursor} (p : Program) (h : i < p.narrationRoom pos) :
    ∃ line serial, p.fetch (offset pos i) = some ⟨line,.nar (some serial)⟩ := by
  cases sc : p.findScene? pos.scene with
  | none => simp [Program.narrationRoom,sc] at h
  | some scene =>
    have found := p.sceneTable.lookup_eq_find pos.scene
    change p.findScene? pos.scene = _ at found
    simpa [Program.fetch,offset,Program.sceneList,← found,sc] using
      Code.narrations_fetch (by simpa [Program.narrationRoom,sc] using h :
        i < scene.stream.narrations pos.pc)

theorem advance {i : Nat} {pos : Cursor} (p : Program) (s : State) (h : i < p.narrationRoom pos) :
    transition p (s.afterNarrations pos i) .advance = some (s.afterNarrations pos (i+1)) := by
  obtain ⟨line,serial,ins⟩ := fetch p h
  change p.fetch ⟨pos.scene,pos.pc+i⟩ = _ at ins
  simp [transition,State.afterNarrations,ins,execute,Nat.add_assoc]

/-- Limit a jump to the first PC where the observation can matter. -/
def before (pos site : Cursor) (room : Nat) : Nat :=
  if pos.scene == site.scene && pos.pc ≤ site.pc then min room (site.pc-pos.pc) else room

theorem before_le {pos site : Cursor} {room : Nat} : before pos site room ≤ room := by
  unfold before; split <;> omega

theorem before_ne {i : Nat} {pos site : Cursor} {room : Nat} (h : i < before pos site room) : offset pos i ≠ site := by
  rintro rfl
  simp [before,offset] at h; omega

private structure Prefix (xs : List Action) (limit : Nat) (keepLast : Bool) where
  count : Nat
  rest : List Action
  bound : count ≤ limit
  split : xs = List.replicate count .advance ++ rest
  terminal : keepLast = true → 0 < count → rest ≠ []

private def takeAdvances (keep : Bool) (limit : Nat) (xs : List Action) : Prefix xs limit keep :=
  go limit 0 xs (by omega) rfl (by omega)
where
  go (fuel count : Nat) (rest : List Action) (size : count+fuel = limit)
      (split : xs = List.replicate count .advance ++ rest)
      (terminal : keep = true → 0 < count → rest ≠ []) : Prefix xs limit keep :=
    match fuel, rest with
    | n+1, .advance :: tail =>
      if stop : keep && tail.isEmpty then ⟨count,_,by omega,split,terminal⟩ else
      go n (count+1) tail (by omega) (by simpa [List.replicate_succ',List.append_assoc] using split)
        (by intro k _ empty; simp [k,empty] at stop)
    | _, remaining => ⟨count,remaining,by omega,split,terminal⟩

/-- Replay an action list in source order. A checker supplies the safe extent
at its current state. Only consecutive advances can consume that extent. -/
@[specialize] private def fold {σ β : Type} (keepLast : Bool) (room : σ → Nat) (jump : σ → Nat → σ)
    (step : σ → Action → Option σ) (empty : σ → Option β) (last : σ → Action → Option β)
    (s : σ) (xs : List Action) : Option β :=
  match xs with
  | [] => empty s
  | a :: tail =>
    let chunk := takeAdvances keepLast (if a == .advance then room s else 0) (a::tail)
    if 0 < chunk.count then fold keepLast room jump step empty last (jump s chunk.count) chunk.rest
    else if tail.isEmpty then last s a else (step s a).bind (fold keepLast room jump step empty last · tail)
termination_by xs.length
decreasing_by
  · have size := congrArg List.length chunk.split
    simp only [List.length_cons,List.length_append,List.length_replicate] at size
    change chunk.rest.length < tail.length+1
    omega
  · simp

private theorem fold_eq {σ β : Type} {keepLast : Bool} {room : σ → Nat} {jump : σ → Nat → σ}
    {step : σ → Action → Option σ} {empty : σ → Option β} {last : σ → Action → Option β}
    (spec : σ → List Action → Option β)
    (nil_ok : ∀ s, spec s [] = empty s)
    (last_ok : ∀ s a, spec s [a] = last s a)
    (step_ok : ∀ s a b tail, spec s (a::b::tail) = (step s a).bind (spec · (b::tail)))
    (jump_ok : ∀ s n rest, 0 < n → n ≤ room s → (keepLast = true → rest ≠ []) →
      spec s (List.replicate n .advance ++ rest) = spec (jump s n) rest) (s : σ) (xs : List Action) :
    fold keepLast room jump step empty last s xs = spec s xs := by
  generalize len : xs.length = size
  induction size using Nat.strongRecOn generalizing xs s with
  | ind size ih =>
    cases xs with
    | nil => simpa [fold] using (nil_ok s).symm
    | cons a tail =>
      rw [fold]
      let chunk := takeAdvances keepLast (if a == .advance then room s else 0) (a::tail)
      change (if 0 < chunk.count then _ else _) = _
      by_cases positive : 0 < chunk.count
      · rw [if_pos positive]
        have size := congrArg List.length chunk.split
        simp only [List.length_cons,List.length_append,List.length_replicate] at size
        change fold _ _ _ _ _ _ (jump s chunk.count) chunk.rest = _
        rw [ih chunk.rest.length (by simp at len; omega) _ _ rfl]
        have bound := chunk.bound
        split at bound <;> try omega
        exact (jump_ok s _ _ positive bound (fun k => chunk.terminal k positive)).symm.trans
          (congrArg (spec s) chunk.split.symm)
      · rw [if_neg positive]
        cases tail with
        | nil => simpa using (last_ok s a).symm
        | cons b more =>
          simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,step_ok]
          cases step s a <;> simp [ih (b::more).length (by simp at len ⊢; omega) _ _ rfl]

/-- Chain the individual transparent advances in a certified span. The
terminal-sensitive checkers require another action after its last advance. -/
private theorem span {σ β : Type} {n : Nat} {keep : Bool} {rest : List Action}
    (run : σ → List Action → Option β) (atPC : Nat → σ)
    (single : ∀ i < n, ∀ tail, (keep = true → tail ≠ []) →
      run (atPC i) (.advance :: tail) = run (atPC (i+1)) tail)
    (terminal : keep = true → rest ≠ []) :
    run (atPC 0) (List.replicate n .advance ++ rest) = run (atPC n) rest := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc]
    exact (ih (fun i h => single i (by omega)) (by simp)).trans (single n (by omega) rest terminal)

/-- The checker may narrow a packed leaf at a watched cursor. Memory is held
fixed only over the span for which its checker proves transparency. -/
@[inline] def run {α β : Type} (p : Program) (keep : Bool) (limit : Cursor → α → Nat → Nat)
    (step : State → α → Action → Option (State × α)) (empty : State → α → Option β)
    (last : State → α → Action → Option β) (s : State) (m : α) :=
  fold keep (fun (s,m) => (s.cursor.map fun pos => limit pos m (p.narrationRoom pos)).getD 0)
    (fun (s,m) n => (s.afterNarrations s.cursor.get! n,m))
    (fun (s,m) => step s m) (fun (s,m) => empty s m) (fun (s,m) => last s m) (s,m)

theorem run_eq {α β : Type} {p : Program} {keep : Bool} {limit : Cursor → α → Nat → Nat}
    {step : State → α → Action → Option (State × α)} {empty : State → α → Option β}
    {last : State → α → Action → Option β} (spec : State → α → List Action → Option β)
    (nil_ok : ∀ s m, spec s m [] = empty s m)
    (last_ok : ∀ s m a, spec s m [a] = last s m a)
    (step_ok : ∀ s m a b tail, spec s m (a::b::tail) =
      (step s m a).bind fun (u,k) => spec u k (b::tail))
    (transparent : ∀ (s : State) m pos i, i < limit pos m (p.narrationRoom pos) → ∀ tail,
      (keep = true → tail ≠ []) →
      spec (s.afterNarrations pos i) m (.advance :: tail) = spec (s.afterNarrations pos (i+1)) m tail)
    (s : State) (m : α) (xs : List Action) :
    run p keep limit step empty last s m xs = spec s m xs := by
  unfold run
  apply fold_eq (σ := State × α) (fun (s,m) => spec s m) (fun (s,m) => nil_ok s m)
    (fun (s,m) => last_ok s m) (fun (s,m) => step_ok s m)
  rintro ⟨s,m⟩ n tail positive bound terminal
  cases cur : s.cursor with
  | none => simp [cur] at bound; omega
  | some pos =>
    simp [cur] at bound ⊢
    have start : s.afterNarrations pos 0 = s := State.afterNarrations_zero cur
    simpa only [start] using span (fun t => spec t m) (s.afterNarrations pos)
      (fun i h => transparent s m pos i (by omega)) terminal

@[inline] def track {α : Type} (p : Program) (limit : Cursor → α → Nat → Nat)
    (update : State → α → Action → α) :=
  let step := fun s m a => (transition p s a).map (·,update s m a)
  run p false limit step (fun s m => some (s,m)) step

theorem track_eq {α : Type} {p : Program} {limit : Cursor → α → Nat → Nat}
    {update : State → α → Action → α} (spec : State → α → List Action → Option (State × α))
    (nil_ok : ∀ s m, spec s m [] = some (s,m))
    (cons_ok : ∀ s m a tail, spec s m (a::tail) =
      (transition p s a).bind fun u => spec u (update s m a) tail)
    (bound : ∀ pos m n, limit pos m n ≤ n)
    (unchanged : ∀ (s : State) m pos i, i < limit pos m (p.narrationRoom pos) →
      update (s.afterNarrations pos i) m .advance = m) (s m xs) :
    track p limit update s m xs = spec s m xs := by
  unfold track
  apply run_eq spec nil_ok
  · intro s m a; rw [cons_ok]; cases transition p s a <;> simp [nil_ok]
  · intro s m a b tail; rw [cons_ok]; cases transition p s a <;> rfl
  · intro s m pos i h tail _
    rw [cons_ok,advance p s (Nat.lt_of_lt_of_le h (bound ..)),unchanged s m pos i h]
    rfl

/-- Replay a supplied history, letting its consumer count a whole narration
span (for example, to retain an exact action offset or a run-length path). -/
@[inline] def scan {α : Type} (p : Program) (update : State → α → Action → α) (advance : α → Nat → α)
    (s : State) (initial : α) :=
  let step := fun (s,m) a => (transition p s a).map (·,update s m a)
  fold false (fun (s,_) => (s.cursor.map p.narrationRoom).getD 0)
    (fun (s,m) n => (s.afterNarrations s.cursor.get! n,advance m n))
    step some step (s,initial)

def runRoom (p : Program) (s : State) (a : Action) : Nat :=
  if a == .advance then (s.cursor.map p.narrationRoom).getD 0 else 0

@[specialize] def scanRun {α : Type} (p : Program) (update : State → α → Action → α)
    (batch : α → Nat → α) (a : Action) (s : State) (m : α) : (count : Nat) → Option (State × α)
  | 0 => some (s,m)
  | left+1 =>
    let n := min (left+1) (runRoom p s a)
    if h : 0 < n then
      scanRun p update batch a (s.afterNarrations s.cursor.get! n) (batch m n) (left+1-n)
    else do
      scanRun p update batch a (← transition p s a) (update s m a) left
termination_by count => count
decreasing_by all_goals omega

/-- Solver paths store newest runs first. Reverse the runs once and consume their
counts directly, retaining the checker's update at every ordinary action. -/
@[inline] def scanMoves {α : Type} (p : Program) (update : State → α → Action → α)
    (batch : α → Nat → α) (s : State) (m : α) (moves : List (Action × Nat)) :=
  moves.reverse.foldlM (fun (u,k) (a,n) => scanRun p update batch a u k n) (s,m)

private theorem fold_eq_inv {σ β : Type} {keepLast : Bool} {inv : σ → Prop}
    {room : σ → Nat} {jump : σ → Nat → σ}
    {step : σ → Action → Option σ} {empty : σ → Option β} {last : σ → Action → Option β}
    (spec : σ → List Action → Option β)
    (nil_ok : ∀ s, inv s → spec s [] = empty s)
    (last_ok : ∀ s a, inv s → spec s [a] = last s a)
    (step_inv : ∀ s a u, inv s → step s a = some u → inv u)
    (step_ok : ∀ s a b tail, inv s → spec s (a::b::tail) = (step s a).bind (spec · (b::tail)))
    (jump_inv : ∀ s n, inv s → 0 < n → n ≤ room s → inv (jump s n))
    (jump_ok : ∀ s n rest, inv s → 0 < n → n ≤ room s → (keepLast = true → rest ≠ []) →
      spec s (List.replicate n .advance ++ rest) = spec (jump s n) rest)
    (s : σ) (hs : inv s) (xs : List Action) :
    fold keepLast room jump step empty last s xs = spec s xs := by
  generalize len : xs.length = size
  induction size using Nat.strongRecOn generalizing xs s with
  | ind size ih =>
    cases xs with
    | nil => simpa [fold] using (nil_ok s hs).symm
    | cons a tail =>
      rw [fold]
      let chunk := takeAdvances keepLast (if a == .advance then room s else 0) (a::tail)
      change (if 0 < chunk.count then _ else _) = _
      by_cases positive : 0 < chunk.count
      · rw [if_pos positive]
        have size := congrArg List.length chunk.split
        simp only [List.length_cons,List.length_append,List.length_replicate] at size
        have bound := chunk.bound
        split at bound <;> try omega
        change fold _ _ _ _ _ _ (jump s chunk.count) chunk.rest = _
        rw [ih chunk.rest.length (by simp at len; omega) _ (jump_inv s _ hs positive bound) _ rfl]
        exact (jump_ok s _ _ hs positive bound (fun k => chunk.terminal k positive)).symm.trans
          (congrArg (spec s) chunk.split.symm)
      · rw [if_neg positive]
        cases tail with
        | nil => simpa using (last_ok s a hs).symm
        | cons b more =>
          simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,step_ok s a b more hs]
          cases hst : step s a with
          | none => rfl
          | some u =>
            simp only [Option.some_bind]
            exact ih (b::more).length (by simp at len ⊢; omega) u (step_inv s a u hs hst) (b::more) rfl

/-- Array-backed packed replay combinator. Threads `ArrState` across all steps without
materializing list-backed `Store` until the caller explicitly projects a `State`. -/
@[inline] def runArr {α β : Type} (p : Program) (keep : Bool) (limit : Cursor → α → Nat → Nat)
    (step : ArrState → α → Action → Option (ArrState × α))
    (empty : ArrState → α → Option β) (last : ArrState → α → Action → Option β)
    (s : State) (m : α) (xs : List Action) : Option β :=
  fold keep (fun (as,m) => (as.cursor.map fun pos => limit pos m (p.narrationRoom pos)).getD 0)
    (fun (as,m) n => (as.afterNarrations as.cursor.get! n, m))
    (fun (as,m) => step as m) (fun (as,m) => empty as m) (fun (as,m) => last as m)
    (ArrState.ofState p.sceneTable.slotTable s, m) xs

theorem runArr_eq {α β : Type} {p : Program} {keep : Bool} {limit : Cursor → α → Nat → Nat}
    {stepArr : ArrState → α → Action → Option (ArrState × α)}
    {step : State → α → Action → Option (State × α)}
    {emptyArr : ArrState → α → Option β} {empty : State → α → Option β}
    {lastArr : ArrState → α → Action → Option β} {last : State → α → Action → Option β}
    (spec : State → α → List Action → Option β)
    (nil_ok : ∀ s m, spec s m [] = empty s m)
    (last_ok : ∀ s m a, spec s m [a] = last s m a)
    (step_ok : ∀ s m a b tail, spec s m (a::b::tail) =
      (step s m a).bind fun (u,k) => spec u k (b::tail))
    (empty_eq : ∀ (as : ArrState) m, as.Inv → emptyArr as m = empty as.toState m)
    (last_eq : ∀ (as : ArrState) m a, as.Inv → lastArr as m a = last as.toState m a)
    (step_eq : ∀ (as : ArrState) m a, as.Inv →
      match stepArr as m a with
      | none => step as.toState m a = none
      | some (u,k) => u.Inv ∧ step as.toState m a = some (u.toState, k))
    (transparent : ∀ (s : State) m pos i, i < limit pos m (p.narrationRoom pos) → ∀ tail,
      (keep = true → tail ≠ []) →
      spec (s.afterNarrations pos i) m (.advance :: tail) = spec (s.afterNarrations pos (i+1)) m tail)
    (s : State) (m : α) (xs : List Action) :
    runArr p keep limit stepArr emptyArr lastArr s m xs = spec s m xs := by
  unfold runArr
  have h := fold_eq_inv (σ := ArrState × α) (inv := fun x => x.1.Inv)
    (keepLast := keep)
    (room := fun (as,m) => (as.cursor.map fun pos => limit pos m (p.narrationRoom pos)).getD 0)
    (jump := fun (as,m) n => (as.afterNarrations as.cursor.get! n, m))
    (step := fun (as,m) => stepArr as m)
    (empty := fun (as,m) => emptyArr as m)
    (last := fun (as,m) => lastArr as m)
    (spec := fun (as,m) => spec as.toState m)
    (fun (as,m) hinv => (nil_ok as.toState m).trans (empty_eq as m hinv).symm)
    (fun (as,m) a hinv => (last_ok as.toState m a).trans (last_eq as m a hinv).symm)
    (fun (as,m) a (u,k) hinv hst => by
      have hs := step_eq as m a hinv
      dsimp only at hst
      rw [hst] at hs
      exact hs.1)
    (fun (as,m) a b tail hinv => by
      dsimp only
      rw [step_ok]
      have hs := step_eq as m a hinv
      cases hst : stepArr as m a with
      | none => rw [hst] at hs; simp [hs]
      | some pair =>
        obtain ⟨u, k⟩ := pair
        rw [hst] at hs
        simp [hs.2])
    (fun (as,_) _ hinv _ _ => ArrState.afterNarrations_inv hinv)
    (fun (as,m) n tail _ positive bound terminal => by
      dsimp only at bound ⊢
      cases cur : as.cursor with
      | none => simp [cur] at bound; omega
      | some pos =>
        simp only [cur, Option.map_some', Option.getD_some, Option.get!_some] at bound ⊢
        have start : as.toState.afterNarrations pos 0 = as.toState :=
          State.afterNarrations_zero (by simp [ArrState.toState, cur])
        simpa only [start, ArrState.afterNarrations_toState] using
          span (fun t => spec t m) (as.toState.afterNarrations pos)
            (fun i hi => transparent as.toState m pos i (by omega)) terminal)
    (ArrState.ofState p.sceneTable.slotTable s, m)
    (ArrState.ofState_inv p.sceneTable.slotTable s) xs
  simpa only [ArrState.ofState_toState] using h

@[inline] def trackArr {α : Type} (p : Program) (limit : Cursor → α → Nat → Nat)
    (update : ArrState → α → Action → α) (s : State) (m : α) (xs : List Action) : Option (State × α) :=
  runArr p false limit
    (fun as m a => (transitionArr p as a).map (·, update as m a))
    (fun as m => some (as.toState, m))
    (fun as m a => (transitionArr p as a).map fun u => (u.toState, update as m a)) s m xs

theorem trackArr_eq {α : Type} {p : Program} {limit : Cursor → α → Nat → Nat}
    {updateArr : ArrState → α → Action → α} {update : State → α → Action → α}
    (spec : State → α → List Action → Option (State × α))
    (nil_ok : ∀ s m, spec s m [] = some (s,m))
    (cons_ok : ∀ s m a tail, spec s m (a::tail) =
      (transition p s a).bind fun u => spec u (update s m a) tail)
    (update_eq : ∀ (as : ArrState) m a, as.Inv → updateArr as m a = update as.toState m a)
    (bound : ∀ pos m n, limit pos m n ≤ n)
    (unchanged : ∀ (s : State) m pos i, i < limit pos m (p.narrationRoom pos) →
      update (s.afterNarrations pos i) m .advance = m) (s m xs) :
    trackArr p limit updateArr s m xs = spec s m xs := by
  unfold trackArr
  apply runArr_eq (step := fun s m a => (transition p s a).map (·, update s m a))
    (empty := fun s m => some (s, m))
    (last := fun s m a => (transition p s a).map (·, update s m a))
    spec nil_ok
  · intro s m a; rw [cons_ok]; cases transition p s a <;> simp [nil_ok]
  · intro s m a b tail; rw [cons_ok]; cases transition p s a <;> rfl
  · intro _ _ _; rfl
  · intro as m a hinv
    have ht := transitionArr_spec p hinv a
    rw [update_eq as m a hinv]
    cases hta : transitionArr p as a with
    | none => rw [hta] at ht; simp [ht]
    | some u => rw [hta] at ht; simp [ht.2]
  · intro as m a hinv
    have ht := transitionArr_spec p hinv a
    rw [update_eq as m a hinv]
    cases hta : transitionArr p as a with
    | none => rw [hta] at ht; simp [ht]
    | some u => rw [hta] at ht; exact ⟨ht.1, by simp [ht.2]⟩
  · intro s m pos i h tail _
    rw [cons_ok, advance p s (Nat.lt_of_lt_of_le h (bound ..)), unchanged s m pos i h]
    rfl

@[inline] def scanArr {α : Type} (p : Program) (update : ArrState → α → Action → α)
    (advance : α → Nat → α) (s : State) (initial : α) (xs : List Action) : Option (State × α) :=
  let step := fun (as, m) a => (transitionArr p as a).map (·, update as m a)
  (fold false (fun (as, _) => (as.cursor.map p.narrationRoom).getD 0)
    (fun (as, m) n => (as.afterNarrations as.cursor.get! n, advance m n))
    step some step (ArrState.ofState p.sceneTable.slotTable s, initial) xs).map
      fun (as, m) => (as.toState, m)

def runRoomArr (p : Program) (as : ArrState) (a : Action) : Nat :=
  if a == .advance then (as.cursor.map p.narrationRoom).getD 0 else 0

@[specialize] def scanRunArr {α : Type} (p : Program) (update : ArrState → α → Action → α)
    (batch : α → Nat → α) (a : Action) (as : ArrState) (m : α) : (count : Nat) → Option (ArrState × α)
  | 0 => some (as, m)
  | left + 1 =>
    let n := min (left + 1) (runRoomArr p as a)
    if h : 0 < n then
      scanRunArr p update batch a (as.afterNarrations as.cursor.get! n) (batch m n) (left + 1 - n)
    else do
      scanRunArr p update batch a (← transitionArr p as a) (update as m a) left
termination_by count => count
decreasing_by all_goals omega

theorem scanRunArr_spec {α : Type} (p : Program)
    (updateArr : ArrState → α → Action → α) (update : State → α → Action → α)
    (batch : α → Nat → α)
    (update_eq : ∀ (as : ArrState) m a, as.Inv → updateArr as m a = update as.toState m a)
    (a : Action) (as : ArrState) (hinv : as.Inv) (m : α) (count : Nat) :
    match scanRunArr p updateArr batch a as m count with
    | none => scanRun p update batch a as.toState m count = none
    | some (u, k) => u.Inv ∧ scanRun p update batch a as.toState m count = some (u.toState, k) := by
  induction count using Nat.strongRecOn generalizing as m with
  | ind count ih =>
    cases count with
    | zero =>
      rw [scanRunArr, scanRun]
      exact ⟨hinv, rfl⟩
    | succ left =>
      rw [scanRunArr, scanRun]
      have hroom : runRoomArr p as a = runRoom p as.toState a := rfl
      rw [hroom]
      by_cases hn : 0 < min (left + 1) (runRoom p as.toState a)
      · simp only [hn, ↓reduceDIte]
        have hsub := ih (left + 1 - min (left + 1) (runRoom p as.toState a)) (by omega)
          (as.afterNarrations as.cursor.get! (min (left + 1) (runRoom p as.toState a)))
          (ArrState.afterNarrations_inv hinv) (batch m (min (left + 1) (runRoom p as.toState a)))
        exact hsub
      · simp only [hn, ↓reduceDIte, Option.bind_eq_bind]
        have ht := transitionArr_spec p hinv a
        rw [update_eq as m a hinv]
        cases hta : transitionArr p as a with
        | none =>
          rw [hta] at ht
          simp [ht]
        | some u =>
          rw [hta] at ht
          obtain ⟨hu, hteq⟩ := ht
          simp only [Option.some_bind, hteq]
          exact ih left (by omega) u hu (update as.toState m a)

@[inline] def scanMovesArr {α : Type} (p : Program) (update : ArrState → α → Action → α)
    (batch : α → Nat → α) (s : State) (m : α) (moves : List (Action × Nat)) : Option (State × α) :=
  (moves.reverse.foldlM (m := Option) (fun (u, k) (a, n) => scanRunArr p update batch a u k n)
    (ArrState.ofState p.sceneTable.slotTable s, m)).map fun (u, k) => (u.toState, k)

theorem scanMovesArr_eq {α : Type} (p : Program)
    (updateArr : ArrState → α → Action → α) (update : State → α → Action → α)
    (batch : α → Nat → α)
    (update_eq : ∀ (as : ArrState) m a, as.Inv → updateArr as m a = update as.toState m a)
    (s : State) (m : α) (moves : List (Action × Nat)) :
    scanMovesArr p updateArr batch s m moves = scanMoves p update batch s m moves := by
  unfold scanMovesArr scanMoves
  suffices ∀ (xs : List (Action × Nat)) (as : ArrState) (m : α), as.Inv →
      (xs.foldlM (m := Option) (fun (u, k) (a, n) => scanRunArr p updateArr batch a u k n) (as, m)).map
        (fun (u, k) => (u.toState, k)) =
      xs.foldlM (m := Option) (fun (u, k) (a, n) => scanRun p update batch a u k n) (as.toState, m) by
    simpa only [ArrState.ofState_toState] using
      this moves.reverse (ArrState.ofState p.sceneTable.slotTable s) m
        (ArrState.ofState_inv p.sceneTable.slotTable s)
  intro xs
  induction xs with
  | nil => intro as m _; rfl
  | cons pair rest ih =>
    intro as m hinv
    obtain ⟨a, n⟩ := pair
    simp only [List.foldlM_cons, Option.bind_eq_bind]
    have hs := scanRunArr_spec p updateArr update batch update_eq a as hinv m n
    cases hr : scanRunArr p updateArr batch a as m n with
    | none => rw [hr] at hs; simp [hs]
    | some next =>
      obtain ⟨u, k⟩ := next
      rw [hr] at hs
      simp only [Option.some_bind, hs.2]
      exact ih u k hs.1

def cursorLE (a b : Cursor) : Bool :=
  a.scene < b.scene || (a.scene == b.scene && a.pc ≤ b.pc)

/-- First cursor at or after the current instruction, in (scene, PC) order. -/
def lookupPC (xs : Array Cursor) (pos : Cursor) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi)/2
    if cursorLE pos xs[mid]! then lookupPC xs pos lo mid else lookupPC xs pos (mid+1) hi
  else lo
termination_by hi-lo

theorem lookupPC_spec (xs : Array Cursor) (pos : Cursor)
    (sorted : ∀ i j : Fin xs.size, i ≤ j → cursorLE xs[i] xs[j] = true)
    (lo hi : Nat) (bound : hi ≤ xs.size)
    (left : ∀ j : Fin xs.size, j.val < lo → cursorLE pos xs[j] = false)
    (right : ∀ j : Fin xs.size, hi ≤ j.val → cursorLE pos xs[j] = true) :
    ∀ j : Fin xs.size, cursorLE pos xs[j] = true ↔ lookupPC xs pos lo hi ≤ j.val := by
  rw [lookupPC]
  split
  · rename_i h
    let mid : Fin xs.size := ⟨(lo+hi)/2, by omega⟩
    have midVal : xs[(lo+hi)/2]! = xs[mid] := getElem!_pos xs ((lo+hi)/2) (by omega)
    dsimp only
    split
    · rename_i hit
      apply lookupPC_spec xs pos sorted lo mid.val (by omega) left
      intro j ge
      have le := sorted mid j ge
      rw [midVal] at hit
      simp only [cursorLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit le ⊢
      omega
    · rename_i miss
      apply lookupPC_spec xs pos sorted (mid.val+1) hi bound _ right
      intro j lt
      have le := sorted j mid (show j.val ≤ mid.val by omega)
      rw [midVal] at miss
      simp only [cursorLE, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
        beq_eq_false_iff_ne] at miss le ⊢
      omega
  · intro j
    constructor
    · intro found
      by_cases lt : j.val < lo
      · cases found.symm.trans (left j lt)
      · omega
    · intro ge
      apply right; omega
termination_by hi-lo

def orderedCursors (cursors : List Cursor) : Array Cursor :=
  (cursors.mergeSort cursorLE).toArray

theorem orderedCursors_sorted (cursors : List Cursor) :
    ∀ i j : Fin (orderedCursors cursors).size, i ≤ j →
      cursorLE (orderedCursors cursors)[i] (orderedCursors cursors)[j] = true := by
  have sorted := List.sorted_mergeSort (le := cursorLE)
    (by
      intro a b c hab hbc
      simp only [cursorLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
      omega)
    (by
      intro a b
      simp only [cursorLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega) cursors
  intro i j le
  by_cases same : i = j
  · subst j
    simp only [cursorLE, beq_self_eq_true, Nat.le_refl, decide_true, Bool.and_self, Bool.or_true]
  · have lt : i.val < j.val := by have ne : i.val ≠ j.val := fun h => same (Fin.ext h); change i.val ≤ j.val at le; omega
    exact List.pairwise_iff_getElem.mp sorted i j (by simpa only [orderedCursors, Array.size_toArray] using i.isLt)
      (by simpa only [orderedCursors, Array.size_toArray] using j.isLt) lt

def indexedRoom (xs : Array Cursor) (pos : Cursor) (room : Nat) : Nat :=
  match xs[lookupPC xs pos 0 xs.size]? with
  | none => room
  | some site => before pos site room

theorem indexedRoom_clear {cursors : List Cursor} {i : Nat} {pos : Cursor} {room : Nat}
    (h : i < indexedRoom (orderedCursors cursors) pos room) :
    i < room ∧ ∀ c ∈ cursors, offset pos i ≠ c := by
  let xs := orderedCursors cursors
  let k := lookupPC xs pos 0 xs.size
  have spec := lookupPC_spec xs pos (orderedCursors_sorted cursors) 0 xs.size (by omega)
    (by intro j lt; omega) (by intro j ge; have := j.isLt; omega)
  change i < (match xs[k]? with | none => room | some site => before pos site room) at h
  constructor
  · split at h
    · exact h
    · exact Nat.lt_of_lt_of_le h before_le
  intro c mem eq
  have member : c ∈ xs := by
    simp only [xs, orderedCursors, Array.mem_toArray, List.mem_mergeSort]
    exact mem
  obtain ⟨j, hj, site⟩ := Array.mem_iff_getElem.mp member
  have target : cursorLE pos xs[j] = true := by
    rw [site, ← eq]
    simp only [cursorLE, offset, beq_self_eq_true, Nat.le_add_right, decide_true,
      Bool.and_self, Bool.or_true]
  have kj := (spec ⟨j, hj⟩).mp target
  have hk : k < xs.size := by omega
  have first := (spec ⟨k, hk⟩).mpr (Nat.le_refl _)
  have last := orderedCursors_sorted cursors ⟨k, hk⟩ ⟨j, hj⟩ kj
  simp only [getElem?_pos xs k hk] at h
  change cursorLE xs[k] xs[j] = true at last
  rw [site, ← eq] at last
  change cursorLE pos xs[k] = true at first
  simp only [cursorLE, offset, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at first last
  have sc : pos.scene = xs[k].scene := by omega
  have pc : pos.pc ≤ xs[k].pc := by omega
  have close := Nat.lt_of_lt_of_le h
    (show before pos xs[k] room ≤ xs[k].pc - pos.pc by
      simpa only [before, sc, beq_self_eq_true, pc, decide_true, Bool.and_self, ↓reduceIte]
        using Nat.min_le_right room (xs[k].pc - pos.pc))
  omega

end Clannad.PackedReplay
