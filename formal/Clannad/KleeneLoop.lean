import Clannad.AutoDag

namespace Clannad.KleeneLoop

/-! A trace records each destination, including the final state. A hit at the
starting vertex is not counted. Thus a first return is always nonempty. -/
variable {α : Type} (R : α → α → Prop) (H : α → Bool)

inductive Walk : α → List α → α → Prop where
  | nil (x) : Walk x [] x
  | cons {x y z xs} : R x y → Walk y xs z → Walk x (y :: xs) z

inductive Avoid : α → List α → α → Prop where
  | nil (x) : Avoid x [] x
  | cons {x y z xs} : R x y → H y = false → Avoid y xs z → Avoid x (y :: xs) z

inductive Hit : α → List α → α → Prop where
  | last {x y} : R x y → H y = true → Hit x [y] y
  | cons {x y z xs} : R x y → H y = false → Hit y xs z → Hit x (y :: xs) z

/-- No blocks means D. Otherwise the first block is P, the remaining
blocks are successive L factors, and the final avoiding suffix is E. -/
inductive Factors : α → List (List α) → List α → α → Prop where
  | exit {x z xs} : Avoid R H x xs z → Factors x [] xs z
  | visit {x y z xs bs tail} : Hit R H x xs y → Factors y bs tail z →
      Factors x (xs :: bs) tail z

def prepend (y : α) : List (List α) × List α → List (List α) × List α
  | ([], tail) => ([], y :: tail)
  | (b :: bs, tail) => ((y :: b) :: bs, tail)

def splitTrace : List α → List (List α) × List α
  | [] => ([], [])
  | y :: ys =>
    let q := splitTrace ys
    if H y then ([y] :: q.1, q.2) else prepend y q

variable {R H} {x y z : α} {xs tail : List α} {bs : List (List α)}

theorem Walk.factor (w : Walk R x xs z) (h : α → Bool) :
    ∃ blocks rest, xs = blocks.flatten ++ rest ∧ Factors R h x blocks rest z := by
  induction w with
  | nil => exact ⟨[],[],rfl,.exit (.nil _)⟩
  | @cons x y z ys edge _ ih =>
    obtain ⟨blocks,rest,rfl,f⟩ := ih
    cases hy : h y with
    | true => exact ⟨[y] :: blocks, rest, rfl, .visit (.last edge hy) f⟩
    | false =>
      cases f with
      | exit a => exact ⟨[],y :: rest,rfl,.exit (.cons edge hy a)⟩
      | visit a b => exact ⟨_,rest,rfl,.visit (.cons edge hy a) b⟩

private theorem Avoid.split (a : Avoid R H x xs z) : splitTrace H xs = ([], xs) := by
  induction a with
  | nil => rfl
  | cons _ no _ ih => simp [splitTrace, no, ih, prepend]

private theorem Hit.split (a : Hit R H x xs y) (rest : List α) :
    splitTrace H (xs ++ rest) = (xs :: (splitTrace H rest).1, (splitTrace H rest).2) := by
  induction a with
  | last _ yes => simp [splitTrace, yes]
  | cons _ no _ ih => simp [splitTrace, no, ih, prepend]

/-- Uniqueness is for each path, not merely a pair of endpoints. -/
theorem Factors.unique (a : Factors R H x bs tail z) :
    splitTrace H (bs.flatten ++ tail) = (bs, tail) := by
  induction a with
  | exit e => exact e.split
  | visit h _ ih => simp only [List.flatten_cons, List.append_assoc, h.split, ih]

private theorem Hit.join (a : Hit R H x xs y) (w : Walk R y tail z) :
    Walk R x (xs ++ tail) z := by
  induction a with
  | last e _ => exact .cons e w
  | cons e _ _ ih => exact .cons e (ih w)

theorem Factors.walk (f : Factors R H x bs tail z) : Walk R x (bs.flatten ++ tail) z := by
  induction f with
  | exit e =>
    simp only [List.flatten_nil, List.nil_append]
    induction e with
    | nil => exact .nil _
    | cons a _ _ ih => exact .cons a ih
  | visit h _ ih =>
    rw [List.flatten_cons, List.append_assoc]
    exact h.join ih

theorem first_return_decomposition :
    Walk R x xs z ↔ ∃ blocks rest, xs = blocks.flatten ++ rest ∧
      Factors R H x blocks rest z ∧ splitTrace H xs = (blocks, rest) := by
  constructor
  · intro w
    obtain ⟨b,t,rfl,f⟩ := w.factor H
    exact ⟨b,t,rfl,f,f.unique⟩
  · rintro ⟨b,t,rfl,f,_⟩
    exact f.walk

inductive Star (L : α → α → Prop) : α → α → Prop where
  | refl (x) : Star L x x
  | step {x y z} : L x y → Star L y z → Star L x z

def Loop (R : α → α → Prop) (H : α → Bool) (x y : α) :=
  H x = true ∧ ∃ trace, Hit R H x trace y

theorem Hit.ends (a : Hit R H x xs y) : H y = true := by
  induction a with
  | last _ yes => exact yes
  | cons _ _ _ ih => exact ih

private theorem Factors.toStar (f : Factors R H x bs tail z) (hx : H x = true) :
    ∃ y, Star (Loop R H) x y ∧ Avoid R H y tail z := by
  induction f with
  | exit e => exact ⟨_,.refl _,e⟩
  | visit h _ ih =>
    obtain ⟨y,l,e⟩ := ih h.ends
    exact ⟨y,.step ⟨hx,_,h⟩ l,e⟩

private theorem Star.withExit (l : Star (Loop R H) x y) (e : Avoid R H y tail z) :
    ∃ path, Walk R x path z := by
  induction l with
  | refl => exact ⟨_,(Factors.exit e).walk⟩
  | step h _ ih =>
    obtain ⟨_,_,a⟩ := h
    obtain ⟨_,w⟩ := ih e
    exact ⟨_,a.join w⟩

/-- Guarded relational form D ∪ P · L* · E. -/
theorem kleene :
    (∃ trace, Walk R x trace z) ↔ (∃ d, Avoid R H x d z) ∨
      ∃ a b p e, Hit R H x p a ∧ Star (Loop R H) a b ∧ Avoid R H b e z := by
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨_,_,_,f⟩ := w.factor H
    cases f with
    | exit e => exact .inl ⟨_,e⟩
    | visit h f =>
      obtain ⟨_,l,e⟩ := f.toStar h.ends
      exact .inr ⟨_,_,_,_,h,l,e⟩
  · rintro (⟨_,d⟩ | ⟨_,_,_,_,p,l,e⟩)
    · exact ⟨_,(Factors.exit d).walk⟩
    · obtain ⟨_,w⟩ := l.withExit e
      exact ⟨_,p.join w⟩

namespace Scene1003
open Generated

/-- The SCC at the menu on line 84, with its actual call/return port. -/
inductive Port where
  | call | helper | menu | dispatch | flagTest | narration | back
  deriving DecidableEq

open Port

def pos : Port → Cursor
  | call => ⟨1003,30⟩
  | helper => ⟨9070,0⟩
  | menu => ⟨1003,31⟩
  | dispatch => ⟨1003,32⟩
  | flagTest => ⟨1003,33⟩
  | narration => ⟨1003,34⟩
  | back => ⟨1003,35⟩

def answer : Slot := ⟨.f,1089⟩
def flag : Slot := ⟨.f,100⟩

def operation : Port → Op
  | call => .call 9070 0
  | helper => .ret
  | menu => .menu answer #[⟨85,some 17001020⟩,⟨86,some 17001030⟩,⟨87,some 17001040⟩]
  | dispatch => .test (.bin .eq (.read answer) (.lit 0)) 72
  | flagTest => .test (.bin .eq (.read flag) (.lit 2)) 36
  | narration => .nar (some 4001800)
  | back => .go 30

def ports := [call,helper,menu,dispatch,flagTest,narration,back]

def check (p : Program) : Bool :=
  ports.all fun k => (p.fetch (pos k)).map Instr.op == some (operation k)

theorem checked : check program = true := by decide +kernel

theorem fetch {p : Program} (ok : check p = true) (k : Port) :
    (p.fetch (pos k)).map Instr.op = some (operation k) :=
  eq_of_beq (List.all_eq_true.mp ok k (by cases k <;> decide))

def stack (base : List Cursor) : Port → List Cursor
  | helper => pos menu :: base
  | _ => base

def Inside (base : List Cursor) (s : State) : Prop :=
  ∃ k, s.cursor = some (pos k) ∧ s.stack = stack base k

def Edge (p : Program) (base : List Cursor) (s t : State) : Prop :=
  Inside base s ∧ Step p s t ∧ Inside base t

def header (s : State) := s.cursor == some (pos menu)

def reset (s : State) := { s with regs := s.regs.write answer 0 }

private def Inv (s t : State) : Prop :=
  t.names = s.names ∧ t.syscomEnabled = s.syscomEnabled ∧
    (t.regs = (reset s).regs ∨
      (t.cursor = some (pos dispatch) ∧ ∃ n : Nat, t.regs = s.regs.write answer n))

variable {p : Program} {base : List Cursor} {s t u : State}

private theorem inside_menu (h : Inside base s) (atMenu : header s = true) :
    s.cursor = some (pos menu) ∧ s.stack = base := by
  obtain ⟨k,c,b⟩ := h
  cases k <;> simp [header,c,pos] at atMenu
  exact ⟨c,b⟩

private theorem run_op (ok : check p = true) {k : Port}
    (cur : s.cursor = some (pos k)) (e : Step p s t) :
    ∃ a, execute p s (pos k) (operation k) a = some t := by
  obtain ⟨a,h⟩ := e
  have f := fetch ok k
  cases hf : p.fetch (pos k) with
  | none => simp [hf] at f
  | some i =>
    simp [hf] at f
    exact ⟨a,by simpa [transition,cur,hf,f] using h⟩

private theorem not_title (inside : Inside base t) : t.cursor ≠ none := by
  obtain ⟨_,c,_⟩ := inside
  simp [c]

/-- Off the feedback menu every internal edge strictly decreases the
    automatic rank. Interrupts leave the component. -/
theorem away_decreases (away : header s = false) (e : Edge program base s t) :
    AutoDag.rank AutoDag.certificate t < AutoDag.rank AutoDag.certificate s := by
  apply AutoDag.decreases AutoDag.certified
  obtain ⟨k,c,_⟩ := e.1
  obtain ⟨a,h⟩ := run_op checked c e.2.1
  have active := not_title e.2.2
  have ha : a = .advance := by
    cases k <;> simp [header,c,pos] at away
    all_goals cases a <;> first | rfl | simp [execute,operation,guard,failure] at h
    split at h
    · cases h; exact False.elim (active rfl)
    · contradiction
  subst a
  have f := fetch checked k
  cases hf : program.fetch (pos k) with
  | none => simp [hf] at f
  | some i =>
    simp [hf] at f
    simpa [transition,c,hf,f] using h

theorem avoiding_bound {trace : List State} (away : header s = false)
    (a : Avoid (Edge program base) header s trace t) :
    trace.length + AutoDag.rank AutoDag.certificate t ≤ AutoDag.rank AutoDag.certificate s := by
  induction a with
  | nil => simp
  | cons edge no _ ih =>
    have drop := away_decreases away edge
    have rest := ih no
    rw [List.length_cons]
    omega

private theorem start (ok : check p = true) (atMenu : header s = true)
    (e : Edge p base s t) : Inv s t := by
  obtain ⟨c,_⟩ := inside_menu e.1 atMenu
  obtain ⟨a,h⟩ := run_op ok c e.2.1
  have active := not_title e.2.2
  cases a <;> simp [operation, execute, guard, failure] at h
  · split at h
    · cases h; exact False.elim (active rfl)
    · contradiction
  · split at h
    · cases h; exact ⟨rfl,rfl,.inr ⟨rfl,_,rfl⟩⟩
    · contradiction

private theorem dispatch_reset (ok : check p = true)
    (cur : u.cursor = some (pos dispatch)) (e : Edge p base u t) (inv : Inv s u) :
    u.regs = (reset s).regs := by
  obtain ⟨_,_,r | ⟨_,n,r⟩⟩ := inv
  · exact r
  by_cases zero : n = 0
  · subst n; exact r
  obtain ⟨a,h⟩ := run_op ok cur e.2.1
  have nz : (n : Int) ≠ 0 := by omega
  cases a <;> simp [operation, execute, Expr.eval, r, Store.read_write, truth, nz] at h
  cases h
  obtain ⟨k,c,_⟩ := e.2.2
  cases k <;> simp [pos] at c

private theorem preserve (ok : check p = true) (inv : Inv s u)
    (away : header u = false) (e : Edge p base u t) : Inv s t := by
  have regs : u.regs = (reset s).regs := by
    rcases inv.2.2 with r | ⟨c,_⟩
    · exact r
    · exact dispatch_reset ok c e inv
  have plain : ∀ v : State, v.names = u.names → v.syscomEnabled = u.syscomEnabled →
      v.regs = u.regs → Inv s v :=
    fun _ a b c => ⟨a.trans inv.1,b.trans inv.2.1,.inl (c.trans regs)⟩
  obtain ⟨k,c,b⟩ := e.1
  obtain ⟨a,h⟩ := run_op ok c e.2.1
  have active := not_title e.2.2
  cases k <;> simp [header,c,pos] at away
  all_goals cases a <;> simp [operation,execute,b,stack,guard,failure] at h
  all_goals try cases h; exact plain _ rfl rfl rfl
  all_goals split at h
  all_goals try cases h; exact plain _ rfl rfl rfl
  all_goals first | contradiction | cases h; exact False.elim (active rfl)

private theorem hit_inv {trace : List State} (ok : check p = true)
    (h : Hit (Edge p base) header u trace t)
    (pre : (u = s ∧ header u = true) ∨ (Inv s u ∧ header u = false)) :
    Inv s t ∧ Inside base t := by
  have advance : ∀ {v w}, Edge p base v w →
      ((v = s ∧ header v = true) ∨ (Inv s v ∧ header v = false)) → Inv s w := by
    rintro v w e (⟨rfl,hv⟩ | ⟨i,hv⟩)
    · exact start ok hv e
    · exact preserve ok i hv e
  induction h with
  | last e _ => exact ⟨advance e pre,e.2.2⟩
  | cons e no _ ih => exact ih (.inr ⟨advance e pre,no⟩)

theorem loop_reset (ok : check p = true) (l : Loop (Edge p base) header s t) :
    t = reset s := by
  obtain ⟨hs,trace,h⟩ := l
  have initial : Inside base s := by cases h <;> exact ‹Edge p base s _›.1
  obtain ⟨cs,bs⟩ := inside_menu initial hs
  obtain ⟨⟨names,sys,r | ⟨bad,_⟩⟩,inside⟩ := hit_inv ok h (.inl ⟨rfl,hs⟩)
  · obtain ⟨ct,bt⟩ := inside_menu inside h.ends
    cases s; cases t
    simp_all only [reset, State.mk.injEq, true_and, and_self]
  · have := h.ends
    simp [header,bad,pos] at this

theorem reset_idempotent (s : State) : reset (reset s) = reset s := by
  simp [reset,Store.write,List.filter_filter]

/-- Exact state equality, including store order, names, stack and syscom.
    The theorem preserves endpoints, not the number of observed choices. -/
theorem collapse (base : List Cursor) (s t : State) :
    Star (Loop (Edge program base) header) s t ↔
      s = t ∨ Loop (Edge program base) header s t := by
  constructor
  · intro path
    induction path with
    | refl => exact .inl rfl
    | step l _ ih =>
      rcases ih with rfl | next
      · exact .inr l
      · rw [loop_reset checked next, loop_reset checked l, reset_idempotent]
        rw [loop_reset checked l] at l
        exact .inr l
  · rintro (rfl | l)
    · exact .refl _
    · exact .step l (.refl _)

/-- Instantiate the path decomposition with at most one first return. -/
theorem reduced_paths (base : List Cursor) (s t : State) :
    (∃ path, Walk (Edge program base) s path t) ↔
      (∃ d, Avoid (Edge program base) header s d t) ∨
      ∃ a b first last, Hit (Edge program base) header s first a ∧
        (a = b ∨ Loop (Edge program base) header a b) ∧
        Avoid (Edge program base) header b last t := by
  simp only [← collapse]
  exact kleene

def place (s : State) (k : Port) : State :=
  { s with cursor := some (pos k), stack := stack s.stack k }

private theorem move (s t : State) (k j : Port) (a : Action)
    (same : s.stack = t.stack)
    (run : execute program (place s k) (pos k) (operation k) a = some (place t j)) :
    Edge program s.stack (place s k) (place t j) := by
  refine ⟨⟨k,rfl,rfl⟩,.act a ?_,⟨j,rfl,by rw [same]; rfl⟩⟩
  have h := fetch checked k
  cases f : program.fetch (pos k) with
  | none => simp [f] at h
  | some i =>
    simp [f] at h
    change ((program.fetch (pos k)).bind fun ins =>
      execute program (place s k) (pos k) ins.op a) = _
    rw [f]
    rw [← h] at run
    exact run

/-- A constructive first return, for every caller and incoming answer.
    The guard is read after the menu has overwritten the answer slot. -/
theorem can_repeat (s : State) (enabled : s.regs.read flag = 2) :
    Loop (Edge program s.stack) header (place s menu) (place (reset s) menu) := by
  let r := reset s
  have choose := move s r menu dispatch (.choose 0) rfl (by rfl)
  have yes := move r r dispatch flagTest .advance rfl (by
    simp [place,operation,execute,Expr.eval,r,reset,Store.read_write,truth,pos,stack])
  have guardOk := move r r flagTest narration .advance rfl (by
    simp [place,operation,execute,Expr.eval,r,reset,Store.read_write,truth,pos,stack,
      show flag ≠ answer by decide,enabled])
  have line := move r r narration back .advance rfl rfl
  have jump := move r r back call .advance rfl rfl
  have push := move r r call helper .advance rfl rfl
  have pop := move r r helper menu .advance rfl rfl
  exact ⟨rfl,_,.cons choose rfl (.cons yes rfl (.cons guardOk rfl (.cons line rfl
    (.cons jump rfl (.cons push rfl (.last pop rfl))))))⟩

end Scene1003
end Clannad.KleeneLoop
