import Clannad.Replay

namespace Clannad

inductive BatchAction where
  | act (a : Action)
  | advances (n : Nat)
  | narration (n : Nat)
  deriving Repr, Inhabited

/-- Proof-free witness segment part shared between explorer data and certified shards. -/
inductive WitnessPart where
  | enter (i : Nat)
  | scene (steps : List BatchAction)
  deriving Repr, Inhabited

def BatchAction.actions : BatchAction → List Action
  | .act a => [a]
  | .advances n => List.replicate n .advance
  | .narration n => List.replicate n .advance

private def localAdvances (p : Program) (id : Nat) (code : Code) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => do
    let c ← s.cursor
    guard (c.scene == id)
    let next ← execute p s c (← code.fetch c.pc).op .advance
    localAdvances p id code n next

private theorem localAdvances_sound {p : Program} {code : Code} {id : Nat}
    {n : Nat} {s t : State}
    (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc) (h : localAdvances p id code n s = some t) :
    replay p s (List.replicate n .advance) = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    cases cur : s.cursor with
    | none => simp [localAdvances,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        cases ins : code.fetch pc with
        | none => simp [localAdvances,cur,ins,guard] at h
        | some i =>
          cases ex : execute p s ⟨id,pc⟩ i.op .advance with
          | none => simp [localAdvances,cur,ins,ex,guard] at h
          | some u =>
            simp only [localAdvances,cur,ins,ex,guard,beq_self_eq_true,↓reduceIte,
              Option.bind_eq_bind,Option.some_bind,Option.pure_def] at h
            simp only [List.replicate_succ,replay,transition,cur,loc,ins,ex,
              Option.bind_eq_bind,Option.some_bind]
            exact ih h
      · simp [localAdvances,cur,guard,eq] at h; contradiction

def localAction (p : Program) (id : Nat) (code : Code) (s : State) (b : BatchAction) : Option State :=
  match b with
  | .advances n => localAdvances p id code n s
  | .act a => do
    let c ← s.cursor
    guard (c.scene == id)
    execute p s c (← code.fetch c.pc).op a
  | .narration n => do
    let c ← s.cursor
    guard (c.scene == id)
    guard (n ≤ code.narrations c.pc)
    return s.afterNarrations c n

private theorem localAction_sound {p : Program} {code : Code} {id : Nat}
    {s : State} {b : BatchAction} {t : State}
    (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc) (h : localAction p id code s b = some t) :
    replay p s b.actions = some t := by
  cases b with
  | advances n => exact localAdvances_sound loc h
  | act a =>
    cases cur : s.cursor with
    | none => simp [localAction,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        cases ins : code.fetch pc with
        | none => simp [localAction,cur,ins,guard] at h
        | some i =>
          simp [localAction,cur,ins,guard] at h
          simp [BatchAction.actions,replay,transition,cur,loc,ins,h]
      · simp [localAction,cur,guard,eq] at h; contradiction
  | narration n =>
    cases cur : s.cursor with
    | none => simp [localAction,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        by_cases room : n ≤ code.narrations pc
        · simp [localAction,cur,guard,room] at h
          cases h
          exact narration_steps loc cur room
        · simp [localAction,cur,guard,room] at h; contradiction
      · simp [localAction,cur,guard,eq] at h; contradiction

def localReplay (p : Program) (id : Nat) (code : Code) (s : State) : List BatchAction → Option State
  | [] => some s
  | b::rest => (localAction p id code s b).bind (fun t => localReplay p id code t rest)

theorem localReplay_sound {p : Program} {code : Code} {id : Nat}
    {s : State} {bs : List BatchAction} {t : State} (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc)
    (h : localReplay p id code s bs = some t) : replay p s (bs.flatMap BatchAction.actions) = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons b rest ih =>
    cases step : localAction p id code s b with
    | none => simp [localReplay,step] at h
    | some u =>
      simp only [List.flatMap_cons,replay_append,localAction_sound loc step,Option.bind_some]
      exact ih (by simpa [localReplay,step] using h)

theorem batch_reachable {p : Program} {code : Code} {id : Nat}
    {s : State} {bs : List BatchAction} {t : State} (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc)
    (h : localReplay p id code s bs = some t) : Reachable p s t :=
  checkWitness_sound p ⟨s,bs.flatMap BatchAction.actions,t⟩ (decide_eq_true (localReplay_sound loc h))

theorem Reachable.trans {p : Program} {s u t : State} (a : Reachable p s u) (b : Reachable p u t) : Reachable p s t := by
  induction a with
  | refl => exact b
  | cons step _ ih => exact .cons step (ih b)

structure SceneView (p : Program) where
  id : Nat
  code : Code
  lookup : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc

def SceneView.ofFind {p : Program} (id : Nat) (sc : Scene)
    (found : p.sceneList.find? (·.id == id) = some sc) : SceneView p :=
  ⟨id,sc.stream,fun pc => by simp [Program.fetch,found]⟩

def sortedSceneIds : List Scene → Bool
  | [] | [_] => true
  | a :: b :: rest => a.id < b.id && sortedSceneIds (b :: rest)

private theorem sortedSceneIds_head_lt {a : Scene} {rest : List Scene}
    (h : sortedSceneIds (a :: rest) = true) : ∀ b ∈ rest, a.id < b.id := by
  induction rest generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [sortedSceneIds, Bool.and_eq_true, decide_eq_true_eq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 b hmem)

theorem find?_eq_of_mem_of_sorted {scenes : List Scene} {sc : Scene}
    (sorted : sortedSceneIds scenes = true) (hmem : sc ∈ scenes) :
    scenes.find? (·.id == sc.id) = some sc := by
  induction scenes with
  | nil => cases hmem
  | cons a rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hlt : a.id < sc.id := sortedSceneIds_head_lt sorted sc hrest
      have hne : (a.id == sc.id) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      have htail : sortedSceneIds rest = true := by
        cases rest with
        | nil => rfl
        | cons b bs => simp only [sortedSceneIds, Bool.and_eq_true] at sorted; exact sorted.2
      simp [List.find?, hne, ih htail hrest]

theorem scene_eq_of_id_eq_of_sorted {scenes : List Scene} {sc1 sc2 : Scene}
    (sorted : sortedSceneIds scenes = true)
    (h1 : sc1 ∈ scenes) (h2 : sc2 ∈ scenes) (hid : sc1.id = sc2.id) :
    sc1 = sc2 := by
  have f1 := find?_eq_of_mem_of_sorted sorted h1
  have f2 := find?_eq_of_mem_of_sorted sorted h2
  rw [hid] at f1
  exact Option.some.inj (f1.symm.trans f2)

inductive Block (p : Program) where
  | single (a : Action)
  | scene (view : SceneView p) (bs : List BatchAction)

def Block.run (p : Program) (s : State) : Block p → Option State
  | .single a => transition p s a
  | .scene v bs => localReplay p v.id v.code s bs

def Block.actions {p : Program} : Block p → List Action
  | .single a => [a]
  | .scene _ bs => bs.flatMap BatchAction.actions

private theorem block_sound {p : Program} {b : Block p} {s t : State} (h : b.run p s = some t) :
    replay p s b.actions = some t := by
  cases b with
  | single a => change transition p s a = some t at h; simp [Block.actions,replay,h]
  | scene v bs => exact localReplay_sound v.lookup h

def scriptRun (p : Program) (s : State) : List (Block p) → Option State
  | [] => some s
  | b::tail => (b.run p s).bind (fun u => scriptRun p u tail)

theorem script_replay {p : Program} {bs : List (Block p)} {s t : State} (ok : scriptRun p s bs = some t) :
    replay p s (bs.flatMap Block.actions) = some t := by
  induction bs generalizing s with
  | nil => exact ok
  | cons b tail ih =>
    cases h : b.run p s with
    | none => simp [scriptRun,h] at ok
    | some u =>
      simp only [List.flatMap_cons,replay_append,block_sound h,Option.bind_some]
      exact ih (by simpa [scriptRun,h] using ok)

theorem script_reachable {p : Program} {bs : List (Block p)} {s t : State} (ok : scriptRun p s bs = some t) : Reachable p s t :=
  checkWitness_sound p ⟨s,bs.flatMap Block.actions,t⟩ (decide_eq_true (script_replay ok))

end Clannad
