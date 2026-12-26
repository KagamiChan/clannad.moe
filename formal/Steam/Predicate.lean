import Clannad.Semantics

/-! Shared preconditions for choice graph verification. The hash and cache only
accelerate construction. Every cached result carries its logical specification. -/
namespace Steam.Reduction
open Clannad

inductive Formula where
  | lit (value : Bool)
  | fork (digest : UInt64) (test : Option Expr) (yes no : Formula)

namespace Formula
instance : Hashable Formula where
  hash
    | .lit b => hash b
    | .fork d .. => d

/-- Stop at shared children even when their parents were built separately. -/
private def same : DecidableEq Formula
  | .lit a, .lit b => decidable_of_iff (a = b) (by simp)
  | .fork d t l r, .fork e u a b =>
      letI := withPtrEqDecEq l a fun _ => same l a
      letI := withPtrEqDecEq r b fun _ => same r b
      decidable_of_iff (d = e ∧ t = u ∧ l = a ∧ r = b) (by simp)
  | .lit _, .fork .. | .fork .., .lit _ => isFalse (by simp)

instance : DecidableEq Formula := fun a b => withPtrEqDecEq a b fun _ => same a b

def combine (test : Option Expr) (s : Store) (yes no : Bool) : Bool :=
  match test with
  | none => yes && no
  | some e => if e.eval s != 0 then yes else no

def eval (s : Store) : Formula → Bool
  | .lit b => b
  | .fork _ t l r => combine t s (eval s l) (eval s r)

abbrev Certified (P : Store → Bool) := { f : Formula // ∀ s, eval s f = P s }

private def simplify (t : Option Expr) (l r : Formula) :
    Certified (fun s => combine t s (eval s l) (eval s r)) := by
  if h : l = r then
    exact ⟨l, by intro s; cases t <;> simp [combine, h]⟩
  else
    let fallback (t : Option Expr) (l r : Formula) : Certified (fun s => combine t s (eval s l) (eval s r)) :=
      ⟨.fork (hash (t,l,r)) t l r, fun _ => rfl⟩
    match t with
    | some (.lit n) =>
      exact ⟨if n != 0 then l else r, by intro s; simp [combine, Expr.eval]; split <;> rfl⟩
    | some _ => exact fallback _ _ _
    | none =>
      match l, r with
      | .lit false, _ | _, .lit false => exact ⟨.lit false, by simp [combine, eval]⟩
      | .lit true, b | b, .lit true => exact ⟨b, by simp [combine, eval]⟩
      | _, _ => exact fallback _ _ _

/-- Normalize counter tests so different sequences of additions can share
the same remaining threshold. Fold comparisons with constant operands. -/
private def reduce : Bin → Expr → Expr → Expr
  | op, .lit i, .lit j => .lit ((Expr.bin op (.lit i) (.lit j)).eval [])
  | .le, .bin .add x (.lit d), .lit n => .bin .le x (.lit (n - d))
  | .ge, .bin .add x (.lit d), .lit n => .bin .ge x (.lit (n - d))
  | .eq, .bin .add x (.lit d), .lit n => .bin .eq x (.lit (n - d))
  | .ne, .bin .add x (.lit d), .lit n => .bin .ne x (.lit (n - d))
  | op, x, y => .bin op x y

private theorem reduce_eval (s : Store) (op : Bin) (x y : Expr) :
    (reduce op x y).eval s = (Expr.bin op x y).eval s := by
  unfold reduce
  split <;> try rfl
  all_goals simp [Expr.eval,truth] <;> split <;> split <;> omega

private def subst (k : Slot) (v : Expr) : Expr → Expr
  | .lit n => .lit n
  | .read r => if r = k then v else .read r
  | .bin op a b =>
    reduce op (subst k v a) (subst k v b)

private theorem subst_eval (s : Store) (k : Slot) (v e : Expr) :
    (subst k v e).eval s = e.eval (s.write k (v.eval s)) := by
  induction e with
  | lit => rfl
  | read r => by_cases h : r = k <;> simp [subst, Expr.eval, Store.read_write, h]
  | bin op a b ia ib =>
    rw [subst, reduce_eval]
    simp only [Expr.eval, ia, ib]

abbrev Rewrite := Formula × Slot × Expr
abbrev Changed (q : Rewrite) := Certified fun s =>
  eval (s.write q.2.1 (q.2.2.eval s)) q.1

structure Cache where
  shared : Std.DHashMap (Option Expr × Formula × Formula) (fun q =>
    Certified fun s => combine q.1 s (eval s q.2.1) (eval s q.2.2)) := {}
  writes : Std.DHashMap Rewrite Changed := {}

def join (t : Option Expr) (l r : Formula) :
    StateM Cache (Certified fun s => combine t s (eval s l) (eval s r)) := do
  let f := simplify t l r
  match f.val with
  | .lit _ => return f
  | .fork .. =>
    let key := (t,l,r)
    if let some prev := (← get).shared.get? key then return prev
    modify fun c => {c with shared := c.shared.insert key f}
    return f

def rewrite (k : Slot) (v : Expr) (f : Formula) : StateM Cache (Changed (f,k,v)) := do
  if let some result := (← get).writes.get? (f,k,v) then return result
  let result ← build k v f
  modify fun c => {c with writes := c.writes.insert (f,k,v) result}
  return result
where
 build (k : Slot) (v : Expr) (f : Formula) : StateM Cache (Changed (f,k,v)) := do
  match f with
  | .lit b => return ⟨.lit b, fun _ => rfl⟩
  | .fork d t l r =>
    -- Substitution can decide the test. Only the selected child matters.
    match h : t.map (subst k v) with
    | some (.lit n) =>
      if hn : n != 0 then
        let a ← rewrite k v l
        return ⟨a.val, by
          intro s
          cases t <;> simp_all [eval, combine, a.property, ← subst_eval, Expr.eval]⟩
      else
        let b ← rewrite k v r
        return ⟨b.val, by
          intro s
          cases t <;> simp_all [eval, combine, b.property, ← subst_eval, Expr.eval]⟩
    | test =>
      let a ← rewrite k v l
      let b ← rewrite k v r
      let out ← join test a.val b.val
      let result : Changed (.fork d t l r,k,v) := ⟨out.val, by
        intro s
        simp only [out.property, ← h, a.property, b.property, eval]
        cases t <;> simp [combine, subst_eval]⟩
      return result

private abbrev Value (s : Store) (f : Formula) := {b : Bool // eval s f = b}

/-- A shared formula can denote exponentially many paths. Evaluate each node once. -/
def evaluate (s : Store) (f : Formula) :
    StateM (Std.DHashMap Formula (Value s)) (Value s f) := do
  if let some b := (← get).get? f then return b
  let b ← compute s f
  modify fun cache => cache.insert f b
  return b
where
 compute (s : Store) (f : Formula) : StateM (Std.DHashMap Formula (Value s)) (Value s f) := do
  match f with
  | .lit b => return ⟨b, rfl⟩
  | .fork _ t l r =>
    let a ← evaluate s l
    let b ← evaluate s r
    return ⟨combine t s a.val b.val, by simp only [eval, a.property, b.property]⟩

abbrev Cert (P : Store → Prop) := { f : Formula // ∀ s, eval s f = true → P s }

structure Memo (Key : Type) [BEq Key] [Hashable Key] (P : Key → Store → Prop) where
  formulas : Cache := {}
  states : Std.DHashMap Key (fun q => Cert (P q)) := {}

def liftF {Key : Type} [BEq Key] [Hashable Key] {P : Key → Store → Prop} {α : Type}
    (action : StateM Cache α) : StateM (Memo Key P) α :=
  fun m => let (a, c) := action m.formulas; (a, {m with formulas := c})

def reject {P : Store → Prop} : Cert P :=
  ⟨.lit false, by simp [eval]⟩

def memoSolve {Key : Type} [BEq Key] [LawfulBEq Key] [Hashable Key]
    {P : Key → Store → Prop}
    (step : (∀ q, StateM (Memo Key P) (Cert (P q))) → ∀ q, StateM (Memo Key P) (Cert (P q)))
    (fuel : Nat) (q : Key) : StateM (Memo Key P) (Cert (P q)) := do
  match fuel with
  | 0 => return reject
  | n + 1 =>
    if let some r := (← get).states.get? q then return r
    let r ← step (memoSolve step n) q
    modify fun m => {m with states := m.states.insert q r}
    return r

theorem eval_congr {x y : Store} (e : ∀ r, x.read r = y.read r) (f : Formula) :
    f.eval x = f.eval y := by
  have ev : ∀ t : Expr, t.eval x = t.eval y := by
    intro t; induction t <;> simp [Expr.eval, e, *]
  induction f with
  | lit => rfl
  | fork _ test l r ih il =>
    cases test <;> simp [eval, combine, ih, il, ev]

/-- A checked register equality allows the continuation to be specialized
at that value. The guard itself remains mandatory. -/
theorem guarded_write (s : Store) (k : Slot) (v : Int) (yes rest : Formula) (d : UInt64) :
    let guard := fork d (some (.bin .eq (.read k) (.lit v))) yes (.lit false)
    (guard.eval s && rest.eval (s.write k v)) = (guard.eval s && rest.eval s) := by
  by_cases h : s.read k = v
  · rw [eval_congr (x := s.write k v) (y := s) _ rest]
    intro r
    simp [Store.read_write, ← h]
    exact fun e => e ▸ rfl
  · simp [eval, combine, Expr.eval, truth, h]

/-- Discharge downstream score tests at the decision where the score is checked. -/
def guardedJoin (guard rest : Formula) :
    StateM Cache (Certified fun s => guard.eval s && rest.eval s) := do
  match guard with
  | .fork d (some (.bin .eq (.read k) (.lit v))) yes (.lit false) =>
    let specialized ← rewrite k (.lit v) rest
    let out ← join none (.fork d (some (.bin .eq (.read k) (.lit v))) yes (.lit false)) specialized.val
    return ⟨out.val, by
      intro s
      simp only [out.property, combine, specialized.property, Expr.eval]
      exact guarded_write s k v yes rest d⟩
  | other => join none other rest

private def projectExpr (keep : Slot → Bool) : Expr → Expr
  | .lit n => .lit n
  | .read r => if keep r then .read r else .lit 0
  | .bin op l r => .bin op (projectExpr keep l) (projectExpr keep r)

def project (keep : Slot → Bool) : Formula → Formula
  | .lit b => .lit b
  | .fork d t l r => .fork d (t.map (projectExpr keep)) (project keep l) (project keep r)

theorem project_eval (keep : Slot → Bool) (s t : Store)
    (agree : ∀ r, t.read r = if keep r then s.read r else 0) (f : Formula) :
    (project keep f).eval s = f.eval t := by
  have ev : ∀ e : Expr, (projectExpr keep e).eval s = e.eval t := by
    intro e
    induction e with
    | lit => rfl
    | read r => cases h : keep r <;> simp [projectExpr, h, Expr.eval, agree]
    | bin op a b ia ib => simp [projectExpr, Expr.eval, ia, ib]
  induction f with
  | lit => rfl
  | fork _ test l r ih il =>
    cases test <;> simp [project, eval, combine, ih, il, ev]

end Formula
end Steam.Reduction
