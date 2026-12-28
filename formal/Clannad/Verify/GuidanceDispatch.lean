import Clannad.Verify.EventNecessity
import Clannad.FlagBits

namespace Clannad.Verify.GuidanceDispatch

open EventNecessity (eval eval_sound)

/-- An exact call suffix is supplied only when an approach returns to its caller.
The remainder of the stack, names and all omitted registers are arbitrary. -/
def Knows (r regs : Store) := ∀ k v, r.lookup k = some v → regs.read k = v

def put (r : Store) (k : Slot) (v : Option Int) : Store :=
  let rest := r.filter (·.1 != k)
  match v with
  | none => rest
  | some n => (k,n) :: rest

theorem put_sound {r regs : Store} (h : Knows r regs) (k : Slot) {v : Option Int}
    {n : Int} (ok : ∀ m, v = some m → n = m) : Knows (put r k v) (regs.write k n) := by
  intro x m hx
  rw [Store.read_write]
  cases v <;> by_cases eq : x = k <;>
    simp [put,List.lookup_cons,Store.lookupFilter r (· != k) x,Store.lookupFilter r (· != k) k,eq,beq_false_of_ne] at hx ⊢
  all_goals first | exact h _ _ hx | exact ok _ (by simp [hx])

structure Goal where
  dst : Observation
  action : Action := .advance
  avoid : Option Cursor := none
  via : Option Observation := none

private def accepts (o : Observation) (a : Action) (c : Cursor) (r : Store) :=
  let holds := fun (e,taken) => (eval r.lookup e).any fun v => (v != 0) == taken
  o.cursor == c && a != .interrupt && o.action.all (· == a) &&
    o.branch.all holds && o.scope.all holds

private theorem accepts_sound {o : Observation} {a : Action} {s : State} {c : Cursor}
    {r : Store} (cur : s.cursor = some c) (h : Knows r s.regs) (ok : accepts o a c r) :
    o.matches s a := by
  have holds (x : Option (Expr × Bool))
      (pass : x.all fun (e,b) => (eval r.lookup e).any fun v => (v != 0) == b) :
      x.all fun (e,b) => (e.eval s.regs != 0) == b := by
    cases x <;> simp [Option.any] at pass ⊢
    split at pass
    · rename_i hv
      simpa [eval_sound h hv] using pass
    · contradiction
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [Observation.matches,cur,Bool.and_eq_true,beq_iff_eq,Option.some.injEq]
  exact ⟨⟨⟨⟨ok.1.1.1.1.symm,ok.1.1.1.2⟩,ok.1.1.2⟩,holds _ ok.1.2⟩,holds _ ok.2⟩

/-- A transfer must match the jump card and its destination on consecutive
states. Neither the destination nor a forbidden cursor can be crossed early. -/
inductive Arrives (p : Program) (g : Goal) : State → Prop where
  | hit {s} : g.via = none → g.dst.matches s g.action → Arrives p g s
  | jump {s t o} : g.via = some o → o.matches s .advance →
      transition p s .advance = some t → g.dst.matches t g.action → Arrives p g s
  | more {s t} : s.cursor ≠ some g.dst.cursor → s.cursor.all (fun c => g.avoid ≠ some c) →
      transition p s .advance = some t → Arrives p g t → Arrives p g s

@[inline] def follow (rec : Cursor → List Cursor → Store → Bool)
    (c : Cursor) (ks : List Cursor) (r : Store) : Op → Bool
  | .nar .. | .event .. | .syscom .. => rec ⟨c.scene,c.pc+1⟩ ks r
  | .set k e => rec ⟨c.scene,c.pc+1⟩ ks (put r k (eval r.lookup e))
  | .go j => rec ⟨c.scene,j⟩ ks r
  | .jump sc j => rec ⟨sc,j⟩ ks r
  | .call sc j => rec ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks) r
  | .ret => match ks with
    | [] => false
    | k :: tail => rec k tail r
  | .test e j =>
    let arm := fun b => rec ⟨c.scene,if b then c.pc+1 else j⟩ ks r
    match eval r.lookup e with
    | some n => arm (n != 0)
    | none => arm true && arm false
  | _ => false

/-- One automatic instruction, independent of the continuation's stopping rule. -/
theorem follow_sound {rec : Cursor → List Cursor → Store → Bool} {p : Program} {s : State}
    {c : Cursor} {ks base : List Cursor} {r : Store} {i : Instr}
    (fetch : p.fetch c = some i) (ok : follow rec c ks r i.op)
    (cur : s.cursor = some c) (stack : s.stack = ks ++ base) (h : Knows r s.regs) :
    ∃ t, transition p s .advance = some t ∧
      ∃ d us v, rec d us v ∧ t.cursor = some d ∧ t.stack = us ++ base ∧ Knows v t.regs := by
  cases op : i.op <;> simp [op,follow] at ok
  case ret =>
    cases ks with
    | nil => contradiction
    | cons k tail =>
      exact ⟨{s with cursor := some k,stack := tail ++ base},
        by simp [transition,cur,fetch,op,execute,stack],_,_,_,ok,rfl,rfl,h⟩
  case test e j =>
    let d := Cursor.mk c.scene (if e.eval s.regs = 0 then j else c.pc+1)
    have pass : rec d ks r := by
      split at ok
      · rename_i bound
        unfold d; rw [eval_sound h bound]
        exact ok
      · simp at ok
        unfold d
        split <;> simp [ok]
    exact ⟨{s with cursor := some d},
      by simp [transition,cur,fetch,op,execute,d]; split <;> simp [*],_,_,_,pass,rfl,stack,h⟩
  all_goals
    simp [transition,cur,fetch,op,execute,stack]
    first | exact ⟨_,_,_,ok,rfl,rfl,h⟩
          | exact ⟨_,_,_,ok,rfl,rfl,put_sound h _ (fun _ b => eval_sound h b)⟩

private def walk (p : Program) (g : Goal) : Nat → Cursor → List Cursor → Store → Bool
  | 0, _, _, _ => false
  | n+1, c, ks, r =>
    if c == g.dst.cursor then g.via.isNone && accepts g.dst g.action c r
    else g.avoid != some c && (p.fetch c).any fun i =>
      if g.via.any (·.cursor == c) then
        g.via.any (fun o => accepts o .advance c r) &&
          i.op == .jump g.dst.cursor.scene g.dst.cursor.pc && accepts g.dst g.action g.dst.cursor r
      else follow (walk p g n) c ks r i.op

private theorem walk_sound {p : Program} {g : Goal} {n : Nat} {c : Cursor}
    {ks base : List Cursor} {r : Store} {s : State}
    (ok : walk p g n c ks r) (cur : s.cursor = some c) (stack : s.stack = ks ++ base)
    (h : Knows r s.regs) : Arrives p g s := by
  induction n generalizing s c ks r with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · simp at ok
      exact .hit ok.1 (accepts_sound cur h ok.2)
    rename_i miss
    obtain ⟨clear,ok⟩ := Bool.and_eq_true_iff.mp ok
    cases fetch : p.fetch c <;> simp only [fetch,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i i
    split at ok
    · cases via : g.via <;> simp [via] at ok
      obtain ⟨⟨a,op⟩,b⟩ := ok
      exact .jump (t := {s with cursor := some g.dst.cursor}) via (accepts_sound cur h a)
        (by simp [transition,cur,fetch,op,execute]) (accepts_sound rfl h b)
    obtain ⟨t,step,_,_,_,pass,pos,stk,reg⟩ := follow_sound fetch ok cur stack h
    exact .more (by simpa [cur] using miss) (by simpa [cur] using clear) step (ih pass pos stk reg)

/-- Fuel bounds the longest automatic segment, including helper calls. -/
def check (p : Program) (c : Cursor) (pick : Option Nat) (r : Store) (ks : List Cursor)
    (g : Goal) :=
  match pick with
  | none => walk p g 6000 c ks r
  | some i => match (p.fetch c).map Instr.op with
    | some (.menu dst opts) => i < opts.size &&
        walk p g 6000 ⟨c.scene,c.pc+1⟩ ks (put r dst (some i))
    | _ => false

theorem check_sound {p : Program} {c : Cursor} {pick : Option Nat} {r : Store}
    {ks base : List Cursor} {g : Goal} (ok : check p c pick r ks g)
    {s : State} (cur : s.cursor = some c) (stack : s.stack = ks ++ base) (h : Knows r s.regs) :
    ∃ t, (match pick with
      | none => s = t
      | some i => transition p s (.choose i) = some t) ∧ Arrives p g t := by
  cases pick with
  | none => exact ⟨s,rfl,walk_sound ok cur stack h⟩
  | some i =>
    cases fetch : p.fetch c <;> simp [check,fetch] at ok
    rename_i ins
    cases op : ins.op <;> simp [op] at ok
    rename_i k opts
    let u := {s with cursor := some ⟨c.scene,c.pc+1⟩, regs := s.regs.write k i}
    exact ⟨u,by simp [transition,cur,fetch,op,execute,guard,ok.1,u],
      walk_sound ok.2 rfl stack (put_sound h k (by simp))⟩

end Clannad.Verify.GuidanceDispatch
