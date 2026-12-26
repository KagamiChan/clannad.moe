import Steam.Guard

namespace Air
open Steam Steam.Reduction Clannad

/-- Chapter-local results from zeroed completion slots. -/
def completion (id : String) : Formula :=
  [(12073,"seen241+415282"), (12074,"seen501+483426"), (12075,"seen610+295948"),
   (12076,"seen703+119682"), (12077,"seen420+355798")].foldr
    (fun (k,exit) rest => .fork (hash k) none (flag k (id == exit).toNat) rest) (.lit true)

-- DREAM records a choice in each group in seen190, seen200 and seen230.
-- Bird restores these slots before testing the alternatives in sequence.
def groups := [[12015,12016,12017],[12021,12022,12023],[12041,12042,12043]]

private def recorded (ks : List Nat) := ks.foldr (fun k rest =>
  Formula.fork (hash k) (some (.bin .eq (.read (slot k)) (.lit 1))) (.lit true) rest) (.lit false)

private theorem recorded_spec (ks : List Nat) (s : Store) :
    (recorded ks).eval s = true ↔ ∃ k ∈ ks, s.read (slot k) = 1 := by
  induction ks with
  | nil => simp [recorded,Formula.eval]
  | cons k ks ih =>
    simp [recorded,Formula.eval,Formula.combine,Expr.eval,truth] at ih ⊢
    rw [ih]

/-- Every DREAM completion supplying the bird chapter must satisfy this
interface. Nothing here assumes that the title admits the player. -/
def handoff (heard : Bool) : String → Formula := fun id =>
  if id == "seen241+415282" then
    groups.foldr (fun ks rest => .fork (hash ks) none (recorded ks) rest)
      (.fork 0 none (flag 12061 0) (flag 12019 (if heard then 1 else 0)))
  else .lit true

theorem handoff_spec (heard : Bool) (s : Store) :
    (handoff heard "seen241+415282").eval s = true ↔
    (∀ ks ∈ groups, ∃ k ∈ ks, s.read (slot k) = 1) ∧
    s.read (slot 12061) = 0 ∧ s.read (slot 12019) = (if heard then 1 else 0) := by
  cases heard <;> simp [handoff,groups,flag,Formula.eval,Formula.combine,Expr.eval,truth,recorded_spec,and_assoc]

/-- Discharge both inputs symbolically, leaving every other slot arbitrary. -/
private def specialize (f : Formula) (history : Nat) :
    Formula.Certified fun s => f.eval ((s.write (slot 12019) history).write (slot 12061) 0) :=
  let a := (Formula.rewrite (slot 12061) (.lit 0) f).run' {}
  let b := (Formula.rewrite (slot 12019) (.lit history) a.val).run' {}
  ⟨b.val, fun s => (b.property s).trans (a.property _)⟩

private def acceptsHistory (f : Formula) (history : Nat) : Bool :=
  (specialize f history).val == Formula.lit true

private theorem history_sound {f history} (ok : acceptsHistory f history = true)
    (s : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history) :
    f.eval s = true := by
  have h := (specialize f history).property s
  rw [eq_of_beq ok] at h
  refine (Formula.eval_congr ?_ f).trans h.symm
  intro r
  simp only [Store.read_write]
  split
  · subst r; exact zero
  · split
    · subst r; exact listened
    · rfl

private def retained (r : Slot) : Bool :=
  r.bank == .f && 12001 ≤ r.index && r.index ≤ 12069

private def protectedHistory (history : Nat) : List (List Nat) → Formula → Bool
  | [], f => acceptsHistory f history
  | ks :: rest, f => ks.all fun k =>
      protectedHistory history rest ((Formula.rewrite (slot k) (.lit 1) f).run' {}).val

private theorem protected_sound {history : Nat} {choices f} (s : Store)
    (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history)
    (ok : protectedHistory history choices f = true)
    (valid : ∀ ks ∈ choices, ∃ k ∈ ks, s.read (slot k) = 1) : f.eval s = true := by
  induction choices generalizing f with
  | nil => exact history_sound ok s zero listened
  | cons ks rest ih =>
    obtain ⟨k,mem,one⟩ := valid ks (by simp)
    let g := (Formula.rewrite (slot k) (.lit 1) f).run' {}
    have h : g.val.eval s = true := ih (List.all_eq_true.mp ok k mem) (fun xs m => valid xs (by simp [m]))
    refine (Formula.eval_congr ?_ f).trans ((g.property s).symm.trans h)
    intro r
    simp only [Store.read_write,Expr.eval]
    split
    · subst r; exact one
    · rfl

/-- Retain the two unconditional checks. Missing arms must additionally
be impossible for every DREAM alternative, with unrelated slots arbitrary. -/
def bird (p : Compiled) (missing : Std.HashSet String) (rows : Rows) (entry root history : Nat) : Bool :=
  acceptsHistory (precondition p rows unrestricted entry root).val history &&
  acceptsHistory (Formula.project retained (precondition p rows (atExit rows unrestricted completion) entry root).val) history &&
  protectedHistory history groups (precondition p rows (Guard.protect missing unrestricted) entry root).val

theorem bird_sound {p missing rows entry root history} (ok : bird p missing rows entry root history = true)
    (s : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history) :
    Matches p rows unrestricted (⟨entry,0⟩,[],root) s :=
  (precondition p rows unrestricted entry root).property s
    (history_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 s zero listened)

theorem bird_completion {p missing rows entry root history} (ok : bird p missing rows entry root history = true)
    (s t : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history)
    (agree : ∀ r, t.read r = if retained r then s.read r else 0) :
    Matches p rows (atExit rows unrestricted completion) (⟨entry,0⟩,[],root) t := by
  apply (precondition p rows (atExit rows unrestricted completion) entry root).property
  rw [← Formula.project_eval retained s t agree]
  exact history_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 s zero listened

/-- Missing arms are excluded at direct roots for every admitted history,
even before zeroing unrelated registers for chapter completion. -/
theorem bird_guard {p missing rows entry root history} (ok : bird p missing rows entry root history = true)
    (s : Store) (zero : s.read (slot 12061) = 0) (listened : s.read (slot 12019) = history)
    (choice : ∀ ks ∈ groups, ∃ k ∈ ks, s.read (slot k) = 1) :
    Matches p rows (Guard.protect missing unrestricted) (⟨entry,0⟩,[],root) s := by
  apply (precondition p rows (Guard.protect missing unrestricted) entry root).property
  exact protected_sound s zero listened (Bool.and_eq_true_iff.mp ok).2 choice

/-- At the DREAM save exit, discharge the full bird guard obligations for the
actual projected save. The two choice roots are distinguished by slot 12019. -/
def chain (p : Compiled) (rows : Rows) (allowed : Post) (entry off on : Nat) (heard : Array Nat) : Post :=
  let continuation := Thunk.mk fun _ =>
    let bird0 := Formula.project retained (precondition p rows allowed entry off).val
    let bird1 := Formula.project retained (precondition p rows allowed entry on).val
    Formula.fork 2 (some (.read (slot 12019))) bird1 bird0
  fun i id => if id == "seen241+415282" then
    .fork 3 none (.fork 4 none (allowed i id) (handoff (heard.contains i) id)) continuation.get
  else allowed i id

theorem chain_sound {p rows allowed entry off on heard i} (s t : Store)
    (agree : ∀ r, t.read r = if retained r then s.read r else 0)
    (ok : (chain p rows allowed entry off on heard i "seen241+415282").eval s = true) :
    Matches p rows allowed (⟨entry,0⟩,[],if s.read (slot 12019) != 0 then on else off) t := by
  simp only [chain, Thunk.get, beq_self_eq_true, if_true, Formula.eval, Formula.combine,
    Bool.and_eq_true, Expr.eval, Formula.project_eval retained s t agree] at ok
  split <;> rename_i h
  · exact (precondition p rows allowed entry on).property t (by simpa only [if_pos h] using ok.2)
  · exact (precondition p rows allowed entry off).property t (by simpa only [if_neg h] using ok.2)
end Air
