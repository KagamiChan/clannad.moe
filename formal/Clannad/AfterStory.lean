import Clannad.Mutation

namespace Clannad

theorem Store.lookupFilter (s : Store) (p : Slot → Bool) (k : Slot) :
    (s.filter (p ·.1)).lookup k = if p k then s.lookup k else none := by
  induction s with
  | nil => simp only [List.filter_nil, List.lookup_nil, ite_self]
  | cons pair tail ih =>
    obtain ⟨r,v⟩ := pair
    by_cases eq : k = r
    · subst r; cases h : p k <;>
        simp only [List.filter, h, List.lookup_cons, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ih]
    · cases h : p r <;>
        simp only [List.filter, h, List.lookup_cons, beq_false_of_ne eq, Bool.false_eq_true, ↓reduceIte, ih]

theorem Store.read_write (s : Store) (r k : Slot) (v : Int) :
    (s.write r v).read k = if k = r then v else s.read k := by
  have f := Store.lookupFilter s (· != r) k
  unfold Store.read Store.write
  split
  · rename_i z
    rw [f]
    have zv : v = 0 := eq_of_beq z
    by_cases e : k = r
    · simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none, zv]
    · simp only [e, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
  · simp only [List.lookup_cons, f]
    by_cases e : k = r
    · simp only [e, beq_self_eq_true, ↓reduceIte, Option.getD_some]
    · simp only [e, beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]

theorem Store.read_persistent (s : Store) (i : Nat) :
    Store.read (s.filter (·.1.bank == .g)) ⟨.g,i⟩ = s.read ⟨.g,i⟩ := by
  simpa only [Store.read, beq_self_eq_true, ↓reduceIte] using
    congrArg (·.getD 0) (Store.lookupFilter s (·.bank == .g) ⟨.g,i⟩)

namespace Mutation

def Locked (r : Store) := r.read clearFlag = 0 ∧ r.read mode < 2

def Outside (c : Cursor) := c.scene ≠ 6800

structure Safe (s : State) : Prop where
  regs : Locked s.regs
  cursor : ∀ c ∈ s.cursor, Outside c
  stack : ∀ c ∈ s.stack, Outside c

private theorem locked_filter {r : Store} (h : Locked r) : Locked (r.filter (·.1.bank == .g)) := by
  simpa only [Locked, mode, clearFlag, Store.read_persistent] using h

private theorem locked_write {r : Store} {dst : Slot} {value : Int} (h : Locked r) (hm : dst ≠ mode)
    (hc : dst ≠ clearFlag ∨ value = 0) : Locked (r.write dst value) := by
  obtain ⟨h1,h2⟩ := h
  simp only [Locked, Store.read_write, Ne.symm hm, if_false, h2, and_true]
  split
  · rename_i eq; exact hc.resolve_left (not_not_intro eq.symm)
  · exact h1

private theorem locked_one {r : Store} (h : Locked r) : Locked (r.write mode 1) := by
  have hne : clearFlag ≠ mode := by decide
  simp only [Locked, Store.read_write, hne, ↓reduceIte, h.1, true_and]
  decide

private def firstGuard := (Generated.program.promotions[0]!).guard
private def secondGuard := (Generated.program.promotions[1]!).guard
private def thirdGuard := (Generated.program.promotions[2]!).guard

private theorem second_off {r : Store} (h : Locked r) : secondGuard.eval r = 0 := by
  have hz : r.read ⟨.g, 1⟩ = 0 := h.1
  have h01 : ((0 : Int) == 1) = false := by decide
  rw [show secondGuard = (Generated.program.promotions[1]'(by decide)).guard from rfl]
  simp only [Generated.program, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    Expr.eval, truth, hz, h01, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    Bool.and_false, Bool.false_and]

private theorem third_off {r : Store} (h : Locked r) : thirdGuard.eval r = 0 := by
  have hlt : ¬ (2 ≤ r.read ⟨.g, 1007⟩) := Int.not_le.mpr h.2
  rw [show thirdGuard = (Generated.program.promotions[2]'(by decide)).guard from rfl]
  simp only [Generated.program, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    Expr.eval, truth, ge_iff_le, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
    bne_self_eq_false, Bool.false_and]

private theorem locked_titleUpdate {r : Store} (h : Locked r) : Locked (titleUpdate mutant r) := by
  let r₁ := if firstGuard.eval r != 0 then r.write mode 1 else r
  have h₁ : Locked r₁ := by dsimp [r₁]; split <;> first | exact locked_one h | exact h
  change Locked (if thirdGuard.eval (if secondGuard.eval r₁ != 0 then r₁.write mode 2 else r₁) != 0
    then (if secondGuard.eval r₁ != 0 then r₁.write mode 2 else r₁).write mode 3
    else (if secondGuard.eval r₁ != 0 then r₁.write mode 2 else r₁))
  simpa only [second_off h₁, third_off h₁, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using h₁

private theorem safe_title {s : State} (h : Safe s) : Safe (title mutant s) :=
  { regs := locked_titleUpdate (r := s.regs.filter (·.1.bank == .g)) (locked_filter h.regs)
    cursor := by intro c hc; cases hc
    stack := by intro c hc; cases hc }

private theorem safe_enter {s : State} {a : Action} {t : State} (h : Safe s) (ok : enterTitle mutant s a = some t) : Safe t := by
  cases a <;> simp only [enterTitle, Option.bind_eq_bind] at ok
  all_goals try contradiction
  rename_i i
  cases i with
  | zero =>
    change some { names := s.names, cursor := some ⟨414,0⟩, regs := s.regs.filter (·.1.bank == .g) } = some t at ok
    cases ok
    exact ⟨locked_filter h.regs,
      (by intro c hc; cases Option.mem_def.mp hc; simp only [Outside]; decide),
      (by intro c hc; cases hc)⟩
  | succ i =>
    cases i with
    | zero =>
      have off : (Generated.program.entries[1]!).guard.eval s.regs = 0 := by
        have hlt : ¬ (2 ≤ s.regs.read ⟨.g, 1007⟩) := Int.not_le.mpr h.regs.2
        rw [show (Generated.program.entries[1]!).guard = (Generated.program.entries[1]'(by decide)).guard from rfl]
        simp only [Generated.program, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
          Expr.eval, truth, ge_iff_le, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have resolved : mutant.entries[0+1]? = some (Generated.program.entries[1]!) := rfl
      simp only [resolved, Option.bind, off, bne_self_eq_false, guard,
        Bool.false_eq_true, ↓reduceIte, failure] at ok
      contradiction
    | succ i =>
      have noEntry : mutant.entries[i+2]? = none := Array.getElem?_eq_none (by change 2 ≤ i+2; omega)
      simp only [noEntry, Option.bind_none] at ok
      contradiction

private theorem safe_execute {p : Program} {s : State} {c : Cursor} {op : Op} {a : Action} {t : State}
    (pt : Safe (title p s)) (h : Safe s) (hc : Outside c) (permit : allowed op = true)
    (ok : execute p s c op a = some t) : Safe t := by
  have hs := h.stack
  have mkSafe : ∀ {r : Store} {cur : Cursor} {stk : List Cursor} {sys : Bool},
      Locked r → Outside cur → (∀ x ∈ stk, Outside x) →
      Safe { s with cursor := some cur, stack := stk, regs := r, syscomEnabled := sys } :=
    fun hr hcur hstk =>
      { regs := hr
        cursor := by intro x hx; cases Option.mem_def.mp hx; exact hcur
        stack := hstk }
  refine execute_cases (motive := fun op _ t => allowed op = true → Safe t) ok
    (set := fun r e hperm => by
      simp only [allowed, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hperm
      exact mkSafe (locked_write h.regs hperm.1 (hperm.2.imp id (fun he => by simp only [he, Expr.eval]))) hc hs)
    (test := fun _ _ _ => by
      split
      · exact mkSafe h.regs hc hs
      · exact mkSafe h.regs hc hs)
    (go := fun _ _ => mkSafe h.regs hc hs)
    (jump := fun _ _ hperm => by
      simp only [allowed, bne_iff_ne] at hperm
      exact mkSafe h.regs hperm hs)
    (call := fun _ _ hperm => by
      simp only [allowed, bne_iff_ne] at hperm
      exact mkSafe h.regs hperm (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hc
        · exact hs x hmem))
    (ret := fun _ => by
      cases hstk : s.stack with
      | nil => exact pt
      | cons dest rest =>
        exact mkSafe h.regs (hs dest (hstk ▸ List.mem_cons_self dest rest))
          (fun x hx => hs x (hstk ▸ List.mem_cons_of_mem dest hx)))
    (returnmenu := fun _ => pt)
    (narInterrupt := fun _ _ _ => pt)
    (menuInterrupt := fun _ _ _ _ => pt)
    (menuChoose := fun _ _ _ _ hperm => by
      simp only [allowed, Bool.and_eq_true, bne_iff_ne] at hperm
      exact mkSafe (locked_write h.regs hperm.1 (Or.inl hperm.2)) hc hs)
    (syscom := fun _ _ => mkSafe h.regs hc hs)
    (narAdvance := fun _ _ => mkSafe h.regs hc hs)
    (event := fun _ _ => mkSafe h.regs hc hs)
    (dialog := fun _ _ hperm => by
      simp only [allowed, Bool.and_eq_true, bne_iff_ne] at hperm
      exact mkSafe (locked_write h.regs hperm.1 (Or.inl hperm.2)) hc hs)
    (nameCheck := fun _ _ _ _ _ hperm => by
      simp only [allowed, Bool.and_eq_true, bne_iff_ne] at hperm
      exact mkSafe (locked_write h.regs hperm.1 (Or.inl hperm.2)) hc hs)
    permit

private theorem safe_step {s t : State} (h : Safe s) (step : Step mutant s t) : Safe t := by
  obtain ⟨a,ok⟩ := step
  cases cur : s.cursor with
  | none => exact safe_enter h (by simpa only [transition, cur] using ok)
  | some c =>
    cases ins : mutant.fetch c with
    | none => simp only [transition, cur, ins, Option.bind_eq_bind, Option.bind_none] at ok; contradiction
    | some i =>
      exact safe_execute (safe_title h) h (h.cursor c cur)
        (Program.checkExplicit_sound audited (fun _ _ => rfl) ins)
        (by simpa only [transition, cur, ins, Option.bind_eq_bind, Option.bind_some] using ok)

private theorem safe_reachable {s t : State} (reach : Reachable mutant s t) (h : Safe s) : Safe t :=
  reach.invariant (fun _ _ step safe => safe_step safe step) h

/-- No play history, including a legal early title return or a custom name,
can enter After Story after suppressing the original Nagisa clear write. -/
theorem blocked_afterStory {t : State} (names : NameMode) (reach : Reachable mutant { names } t) :
    t.regs.read clearFlag = 0 ∧ t.regs.read mode < 2 ∧ ∀ c ∈ t.cursor, c.scene ≠ 6800 := by
  have start : Safe {names} := ⟨(by change (0 : Int) = 0 ∧ (0 : Int) < 2; decide),
    (by intro c hc; cases hc), (by intro c hc; cases hc)⟩
  have h := safe_reachable reach start
  exact ⟨h.regs.1,h.regs.2,h.cursor⟩

end Mutation
end Clannad
