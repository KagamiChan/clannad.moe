import Steam.Reduction

namespace Air
open Steam Steam.Reduction Clannad

/-- Chapter-local results from zeroed completion slots. -/
def completion (id : String) : Formula :=
  [(12073,"seen241+415282"), (12074,"seen501+483426"), (12075,"seen610+295948"),
   (12076,"seen703+119682"), (12077,"seen420+355798")].foldr
    (fun (k,exit) rest => .fork (hash k) none (flag k (id == exit).toNat) rest) (.lit true)

/-- Every DREAM completion supplying the bird chapter must satisfy this
interface. Nothing here assumes that the title admits the player. -/
def handoff (heard : Bool) : String → Formula := fun id =>
  if id == "seen241+415282" then
    .fork 0 none (flag 12061 0)
      (flag 12019 (if heard then 1 else 0))
  else .lit true

theorem handoff_spec (heard : Bool) (s : Store) :
    (handoff heard "seen241+415282").eval s = true ↔
    s.read (slot 12061) = 0 ∧ s.read (slot 12019) = (if heard then 1 else 0) := by
  cases heard <;> simp [handoff,flag,Formula.eval,Formula.combine,Expr.eval,truth]

/-- Discharge both inputs symbolically, leaving every other slot arbitrary. -/
private def acceptsHistory (f : Formula) (history : Nat) : Bool :=
  let a := (Formula.rewrite (slot 12061) (.lit 0) f).run' {}
  let b := (Formula.rewrite (slot 12019) (.lit history) a.val).run' {}
  b.val == Formula.lit true

private theorem history_sound {f history} (ok : acceptsHistory f history = true)
    (s : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history) :
    f.eval s = true := by
  let a := (Formula.rewrite (slot 12061) (.lit 0) f).run' {}
  let b := (Formula.rewrite (slot 12019) (.lit history) a.val).run' {}
  have eq : b.val = .lit true := eq_of_beq ok
  have h : b.val.eval s = true := by rw [eq]; rfl
  simp only [b.property, a.property, Expr.eval] at h
  have congruent (x y : Store) (e : ∀ r, x.read r = y.read r) :
      ∀ t : Formula, t.eval x = t.eval y := by
    have ev : ∀ t : Expr, t.eval x = t.eval y := by
      intro t; induction t <;> simp [Expr.eval, e, *]
    intro t
    induction t with
    | lit => rfl
    | fork _ test l r ih il =>
      cases test <;> simp [Formula.eval, Formula.combine, ih, il, ev]
  rw [← congruent ((s.write (slot 12019) history).write (slot 12061) 0) s _ f]
  · exact h
  · intro r
    simp only [Store.read_write, Expr.eval]
    split
    · subst r; exact zero.symm
    · split
      · subst r; exact listened.symm
      · rfl


private def retained (r : Slot) : Bool :=
  r.bank == .f && 12001 ≤ r.index && r.index ≤ 12069

private def projectExpr : Expr → Expr
  | .lit n => .lit n
  | .read r => if retained r then .read r else .lit 0
  | .bin op l r => .bin op (projectExpr l) (projectExpr r)

private def project : Formula → Formula
  | .lit b => .lit b
  | .fork d t l r => .fork d (t.map projectExpr) (project l) (project r)

private theorem project_eval (s t : Store)
    (agree : ∀ r, t.read r = if retained r then s.read r else 0) (f : Formula) :
    (project f).eval s = f.eval t := by
  have ev : ∀ e : Expr, (projectExpr e).eval s = e.eval t := by
    intro e
    induction e with
    | lit => rfl
    | read r => cases h : retained r <;> simp [projectExpr,h,Expr.eval,agree]
    | bin op a b ia ib => simp [projectExpr,Expr.eval,ia,ib]
  induction f with
  | lit => rfl
  | fork d test l r ih il =>
    cases test <;> simp [project,Formula.eval,Formula.combine,ih,il,ev]

/-- Keep the structural check for arbitrary unrelated registers. Additionally
check all chapter results for every projected input with this history. -/
def bird (p : Compiled) (rows : Rows) (entry root history : Nat) : Bool :=
  acceptsHistory (precondition p rows unrestricted entry root).val history &&
  acceptsHistory (project (precondition p rows (atExit rows unrestricted completion) entry root).val) history

theorem bird_sound {p rows entry root history} (ok : bird p rows entry root history = true)
    (s : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history) :
    Matches p rows unrestricted (⟨entry,0⟩,[],root) s :=
  (precondition p rows unrestricted entry root).property s
    (history_sound (Bool.and_eq_true_iff.mp ok).1 s zero listened)

theorem bird_completion {p rows entry root history} (ok : bird p rows entry root history = true)
    (s t : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history)
    (agree : ∀ r, t.read r = if retained r then s.read r else 0) :
    Matches p rows (atExit rows unrestricted completion) (⟨entry,0⟩,[],root) t := by
  apply (precondition p rows (atExit rows unrestricted completion) entry root).property
  rw [← project_eval s t agree]
  exact history_sound (Bool.and_eq_true_iff.mp ok).2 s zero listened

/-- At the DREAM save exit, discharge the full bird guard obligations for the
actual projected save. The two choice roots are distinguished by slot 12019. -/
def chain (p : Compiled) (rows : Rows) (allowed : Post) (entry off on : Nat) (heard : Array Nat) : Post :=
  fun i id => if id == "seen241+415282" then
    let bird0 := project (precondition p rows allowed entry off).val
    let bird1 := project (precondition p rows allowed entry on).val
    let continuation := Formula.fork 2 (some (.read (slot 12019))) bird1 bird0
    .fork 3 none (.fork 4 none (allowed i id) (handoff (heard.contains i) id)) continuation
  else allowed i id

theorem chain_sound {p rows allowed entry off on heard i} (s t : Store)
    (agree : ∀ r, t.read r = if retained r then s.read r else 0)
    (ok : (chain p rows allowed entry off on heard i "seen241+415282").eval s = true) :
    Matches p rows allowed (⟨entry,0⟩,[],if s.read (slot 12019) != 0 then on else off) t := by
  simp only [chain, beq_self_eq_true, if_true, Formula.eval, Formula.combine,
    Bool.and_eq_true, Expr.eval, project_eval s t agree] at ok
  split <;> rename_i h
  · exact (precondition p rows allowed entry on).property t (by simpa only [if_pos h] using ok.2)
  · exact (precondition p rows allowed entry off).property t (by simpa only [if_neg h] using ok.2)
end Air
