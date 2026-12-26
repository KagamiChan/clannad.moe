import Clannad.FlagBits
import Clannad.EndingFlow

namespace Clannad.CastDispatch

/-- A physical destination predicted from the initial store. Unclaimed
arms carry no obligation, even if another input is needed there. -/
inductive Plan where
  | hit (dest : Cursor)
  | fork (guard : Expr) (yes no : Plan)
  | unclaimed

def Plan.predict (r : Store) : Plan → Option Cursor
  | .hit d => some d
  | .fork e y n => if e.eval r != 0 then y.predict r else n.predict r
  | .unclaimed => none

def Plan.targets : Plan → List Cursor
  | .hit d => [d]
  | .fork _ y n => y.targets ++ n.targets
  | .unclaimed => []

def Plan.safe (k : Slot) : Plan → Bool
  | .fork e y n => Ending.readsOnly (· != k) e && y.safe k && n.safe k
  | _ => true

private theorem unchanged {k : Slot} {q : Plan} (ok : q.safe k = true) (r : Store) (v : Int) :
    q.predict (r.write k v) = q.predict r := by
  induction q with
  | fork e y n iy ineg =>
    simp only [Plan.safe,Bool.and_eq_true] at ok
    have eq := Ending.eval_eq_on_reads (s := r.write k v) (t := r)
      (by intro j h; simp at h; simp [Store.read_write,h]) ok.1.1
    simp only [Plan.predict,eq,iy ok.1.2,ineg ok.2]
  | _ => rfl

private def select (q : Plan) (e : Expr) (b : Bool) : Plan :=
  match q with
  | .fork g y n => if g = e then (if b then y else n) else q
  | _ => q

private theorem selected (q : Plan) (e : Expr) (r : Store) :
    (select q e (e.eval r != 0)).predict r = q.predict r := by
  cases q with
  | fork g y n =>
    by_cases eq : g = e
    · cases h : (e.eval r != 0) <;> simp only [select,eq,h,Plan.predict,if_true,Bool.false_eq_true,if_false]
    · simp [select,eq]
  | _ => rfl

/-- The first of the declared destinations reached by uninterrupted advances. -/
inductive First (p : Program) (targets : List Cursor) (d : Cursor) : State → Prop where
  | here {s} : s.cursor = some d → First p targets d s
  | next {s t c} : s.cursor = some c → c ∉ targets →
      transition p s .advance = some t → First p targets d t → First p targets d s

private def follow (cont : Cursor → Plan → Bool) (c : Cursor) (q : Plan) : Op → Bool
  | .set k _ => q.safe k && cont {c with pc := c.pc+1} q
  | .nar _ | .event _ | .syscom _ => cont {c with pc := c.pc+1} q
  | .go pc => cont {c with pc} q
  | .test e pc => cont {c with pc := c.pc+1} (select q e true) &&
      cont {c with pc} (select q e false)
  | _ => false

private def skip : Plan → Bool | .unclaimed => true | _ => false

private def walk (p : Program) (targets : List Cursor) : Nat → Cursor → Plan → Bool
  | 0, _, _ => false
  | fuel+1, c, q =>
    if skip q then true else
    match p.fetch c with
    | none => false
    | some i =>
      if c ∈ targets then match q with
        | .hit d => c == d
        | _ => false
      else follow (walk p targets fuel) c q i.op

private theorem sound {p : Program} {targets : List Cursor} {fuel : Nat} {c d : Cursor}
    {q : Plan} {s : State} (ok : walk p targets fuel c q = true)
    (pos : s.cursor = some c) (pred : q.predict s.regs = some d) : First p targets d s := by
  induction fuel generalizing s c q with
  | zero => contradiction
  | succ fuel ih =>
    have live : skip q = false := by cases q <;> first | rfl | contradiction
    simp only [walk,live,Bool.false_eq_true,if_false] at ok
    split at ok
    · contradiction
    rename_i i f
    split at ok
    · cases q <;> simp [Plan.predict] at ok pred
      exact .here (by rw [pos,ok,pred])
    rename_i away
    cases op : i.op <;> simp only [op,follow,Bool.and_eq_true] at ok <;> try contradiction
    all_goals refine .next pos away (by unfold transition; rw [pos]; simp only [f,Option.bind_eq_bind,Option.bind,op,execute]; rfl) ?_
    all_goals try exact ih ok rfl pred
    · exact ih ok.2 rfl ((unchanged ok.1 _ _).trans pred)
    · rename_i e pc
      have h := (selected q e s.regs).trans pred
      cases b : (e.eval s.regs != 0) <;> rw [b] at h
      · exact ih ok.2 rfl h
      · exact ih ok.1 rfl h

def check (p : Program) (c : Cursor) (q : Plan) :=
  walk p q.targets 256 c q

theorem check_sound {p : Program} {c d : Cursor} {q : Plan} {s : State}
    (ok : check p c q = true) (pos : s.cursor = some c) (pred : q.predict s.regs = some d) :
    First p q.targets d s := sound ok pos pred

private def chosen (k : Slot) (q : Plan) :=
  Plan.fork (.bin .eq (.read k) (.lit 0)) q .unclaimed

def checkChoice (p : Program) (c : Cursor) (q : Plan) : Bool :=
  match (p.fetch c).map Instr.op with
  | some (.menu k opts) => 0 < opts.size && q.safe k &&
      check p {c with pc := c.pc+1} (chosen k q)
  | _ => false

theorem checkChoice_sound {p : Program} {c d : Cursor} {q : Plan} {s : State}
    (ok : checkChoice p c q = true) (pos : s.cursor = some c) (pred : q.predict s.regs = some d) :
    ∃ t, transition p s (.choose 0) = some t ∧ First p q.targets d t := by
  unfold checkChoice at ok
  split at ok <;> try contradiction
  rename_i k opts f
  cases fetch : p.fetch c <;> simp [fetch] at f
  rename_i i
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨{s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write k 0}, ?_, ?_⟩
  · simp [transition,pos,fetch,f,execute,guard,ok.1.1]
  · have h : (chosen k q).predict (s.regs.write k 0) = some d := by
      simp [chosen,Plan.predict,Expr.eval,Store.read_write,truth,unchanged ok.1.2,pred]
    simpa only [chosen,Plan.targets,List.append_nil] using
      check_sound (s := {s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write k 0}) ok.2 rfl h

def flagTest (i : Nat) (v : Int := 1) : Expr := .bin .eq (.read ⟨.f,i⟩) (.lit v)

private def watched (ids : List Nat) (k : Slot) := k.bank == .f && ids.contains k.index

def checkFlags (p : Program) (ids : List Nat) := FlagBits.audit (watched ids) p

/-- The script's zero tests mean absence of the corresponding replay flag,
including after title resets and re-entry. -/
theorem zero_iff {p : Program} {ids : List Nat} {i : Nat} {s : State} {names : NameMode}
    (ok : checkFlags p ids = true) (mem : i ∈ ids) (reach : Reachable p {names} s) :
    (flagTest i 0).eval s.regs ≠ 0 ↔ s.regs.read ⟨.f,i⟩ ≠ 1 := by
  have bit := FlagBits.binary (watched := watched ids) ok reach ⟨.f,i⟩ (by simp [watched,mem])
  rcases bit with h | h <;> simp [flagTest,Expr.eval,h,truth]

end Clannad.CastDispatch
