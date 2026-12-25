import Clannad.Replay

namespace Clannad.Ports

def frame (s : State) (tail : List Cursor) : State := {s with stack := s.stack ++ tail}

/-- Stop before a title exit or the first pop across the frame boundary. -/
def inner (p : Program) (floor : Nat) (s : State) (a : Action) : Option State := do
  let _ ← s.cursor
  let t ← transition p s a
  if t.cursor.isSome ∧ floor ≤ t.stack.length then some t else none

def balanced (p : Program) (floor : Nat) (s : State) : List Action → Option State
  | [] => some s
  | a :: as => (inner p floor s a).bind (fun t => balanced p floor t as)

def pops (p : Program) (s : State) (a : Action) : Bool :=
  s.stack.isEmpty && a == .advance &&
    (s.cursor.bind p.fetch).any (fun i => i.op == .ret)

def resume (s : State) (d : Cursor) (tail : List Cursor) : State :=
  {s with cursor := some d, stack := tail}

def attach (tail : List Cursor) (t : State) :=
  if t.cursor.isSome then frame t tail else t

/-- Only a return from depth zero observes the continuation. Title exits
discard it and invalid actions stay invalid. -/
private theorem dispatch (p : Program) (s : State) (c : Cursor) (cur : s.cursor = some c)
    (tail : List Cursor) (a : Action) :
    transition p (frame s tail) a =
    if pops p s a then some (match tail with
      | [] => title p s
      | d :: rest => resume s d rest)
    else (transition p s a).map (attach tail) := by
  cases f : p.fetch c with
  | none => simp [frame,cur,transition,f,pops]
  | some i =>
    cases i with | mk line op =>
      simp only [frame,cur,transition,f,pops,Option.bind_eq_bind,Option.some_bind,Option.any_some]
      cases op <;> cases a <;> simp [execute,attach,frame,guard,title,resume]
      case ret.advance => cases st : s.stack <;> cases tail <;> simp [attach,frame]
      case nameCheck.advance => cases s.names <;> simp [attach,frame]; rename_i k; cases p.nameProfiles[k]? <;> simp [attach,frame]
      all_goals split <;> simp_all [attach,frame] <;> try rfl

private theorem inner_frame (p : Program) (s : State) (tail : List Cursor) (a : Action) :
    inner p tail.length (frame s tail) a = (inner p 0 s a).map (frame · tail) := by
  cases cur : s.cursor with
  | none => simp [inner,frame,cur]
  | some c =>
    have cf : (frame s tail).cursor = some c := cur
    simp only [inner,cf,cur,Option.bind_eq_bind,Option.some_bind,dispatch p s c cur]
    split
    · rename_i h
      cases fi : p.fetch c <;> simp [pops,cur,fi] at h
      obtain ⟨⟨st,rfl⟩,op⟩ := h
      cases tail <;> simp [transition,cur,fi,op,execute,st,title,resume]
    · cases transition p s a with
      | none => rfl
      | some u => cases cu : u.cursor <;> simp [attach,cu,frame]

/-- Equality of partial functions gives both lifting and stripping of a
caller suffix, without inspecting the calls nested inside the run. -/
theorem balanced_frame (p : Program) (s : State) (tail : List Cursor) (as : List Action) :
    balanced p tail.length (frame s tail) as =
      (balanced p 0 s as).map (frame · tail) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [balanced, inner_frame, balanced]
    cases inner p 0 s a <;> simp [ih]

theorem balanced_replay {p floor s as t} (h : balanced p floor s as = some t) :
    replay p s as = some t := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
    cases ex : transition p s a with
    | none => simp [balanced,inner,ex] at h
    | some u =>
      simp only [replay, ex, Option.bind_some]
      apply ih
      cases cs : s.cursor <;> cases cu : u.cursor <;> by_cases ok : floor ≤ u.stack.length <;>
        simp_all [balanced,inner,guard]

inductive Port where
  | returned (s : State)
  | exit (a : Action) (t : State)
  | stuck
  deriving DecidableEq

/-- A failed action is stuck for this trace. A successful action that
stays inside the callee is not an exit port. -/
def boundary (p : Program) (s : State) (a : Action) : Option Port :=
  if pops p s a then some (.returned s) else
    match transition p s a with
    | none => some .stuck
    | some t => if t.cursor.isSome then none else some (.exit a t)

def summary (p : Program) (s : State) (as : List Action) (a : Action) : Option Port := do
  let u ← balanced p 0 s as
  let _ ← u.cursor
  boundary p u a

def Port.bind (d : Cursor) (tail : List Cursor) (k : State → Option State) : Port → Option State
  | .returned u => k (resume u d tail)
  | .exit _ t => some t
  | .stuck => none

/-- Substitute any continuation at a balanced return. Title exits,
including narration interrupts, bypass it even under nested calls. -/
theorem call_bind {p s as a port} (cert : summary p s as a = some port)
    (d : Cursor) (tail : List Cursor) (k : State → Option State) :
    (replay p (frame s (d :: tail)) (as ++ [a])).bind
      (fun t => if t.cursor.isSome then k t else some t) = port.bind d tail k := by
  cases h : balanced p 0 s as with
  | none => simp [summary,h] at cert
  | some u =>
    cases cur : u.cursor with
    | none => simp [summary,h,cur] at cert
    | some c =>
      have lift := balanced_frame p s (d :: tail) as
      rw [h,Option.map_some'] at lift
      rw [replay_append,balanced_replay lift]
      simp only [summary,h,cur,Option.bind_eq_bind,Option.some_bind,boundary] at cert
      simp only [Option.bind_eq_bind,Option.some_bind,replay,dispatch p u c cur]
      split at cert
      · rename_i yes
        cases cert
        simp [yes,Port.bind,resume]
      · rename_i no
        cases ex : transition p u a with
        | none => simp [ex] at cert; subst port; simp [no,Port.bind]
        | some t =>
          cases ct : t.cursor <;> simp [ex,ct] at cert
          subst port
          simp [no,Port.bind,attach,ct]

end Clannad.Ports
