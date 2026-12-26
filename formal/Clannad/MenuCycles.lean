import Clannad.KleeneLoop

namespace Clannad.KleeneLoop.MenuCycles

/-! A component is described by instruction ranges, independently of the
caller stack. The same certificate therefore covers both copies of each
of the three shared subroutines. Ranges are inclusive. -/

structure Region where
  site : Cursor
  spans : List (Nat × Nat)
  flags : List Nat

def regions : List Region := [
  ⟨⟨4418,242⟩, [(229,238),(241,243),(245,247),(250,266),(269,273)], [406,407]⟩,
  ⟨⟨555,5⟩, [(0,124),(146,148)], []⟩,
  ⟨⟨1003,31⟩, [(30,35)], []⟩,
  ⟨⟨1004,113⟩, [(111,117),(164,165),(181,181),(222,222),(257,259)], [111]⟩,
  ⟨⟨1005,41⟩, [(39,45),(92,93),(109,109),(150,150),(185,187),(189,190),
    (258,258),(332,334)], [112]⟩,
  ⟨⟨1006,12⟩, [(10,16),(71,72),(100,100),(150,150),(193,195),(197,213)], [113,116,117]⟩,
  ⟨⟨1008,3⟩, [(1,7),(39,73)], [114,119,120,122]⟩,
  ⟨⟨1009,13⟩, [(12,17),(58,58),(119,126)], []⟩,
  ⟨⟨1503,385⟩, [(384,386),(390,401),(405,405),(409,409)], [800]⟩,
  ⟨⟨1503,420⟩, [(419,421),(437,448),(450,450),(452,452)], [800]⟩,
  ⟨⟨6428,249⟩, [(159,159),(249,520),(552,629),(688,850),(874,1059),(1071,1090),
    (1092,1140),(1168,1198),(1329,1329),(1340,1347)], [25,822,823,824,825]⟩,
  ⟨⟨7400,57⟩, [(56,62),(121,125),(216,228),(355,360),(457,462),(573,606),
    (608,609),(611,612),(614,615)], [621]⟩]

def ports (r : Region) : List Cursor :=
  let main := r.spans.flatMap fun (lo,hi) =>
    (List.range' lo (hi+1-lo)).map fun pc => Cursor.mk r.site.scene pc
  if r.site.scene == 6428 then
    main ++ ([6,7,8,9,10,11,12,14,15,37,38,39,40,41,42,43].map (Cursor.mk 9071))
  else if 1003 ≤ r.site.scene && r.site.scene ≤ 1009 then ⟨9070,0⟩ :: main
  else main

/-- Place the loop prelude after the body. Three out-of-line conditional
arms in 7400 are placed immediately before their join points. -/
private def weight (r : Region) (c : Cursor) : Nat :=
  let i := c.pc
  if c.scene == 9070 then 1
  else if c.scene == 9071 then if i ≤ 10 then 60-i else if i ≤ 12 then 1 else 46-i
  else if i == r.site.pc then 0
  else if i < r.site.pc then 600-i
  else if c.scene == 7400 && 608 ≤ i then
    if i == 610 || i == 613 then 0 else
    if i ≤ 609 then (1400-604)*100 + (610-i)
    else if i ≤ 612 then (1400-458)*100 + (613-i)
    else (1400-357)*100 + (616-i)
  else (1400-i)*100

private def drops (r : Region) (c : Cursor) (op : Op) : Bool :=
  let w := weight r c
  let atPc := fun i => weight r ⟨c.scene,i⟩
  let next := atPc (c.pc+1)
  if c == r.site then op matches .menu ..
  else match op with
    | .test _ dest => max next (atPc dest) < w
    | .go dest => atPc dest < w
    | .call id dest => weight r ⟨id,dest⟩ + next < w
    | .ret => 0 < w
    | .jump .. | .returnmenu => false
    | _ => next < w

def rank (r : Region) (s : State) :=
  (s.cursor.map (weight r)).getD 0 + (s.stack.map (weight r)).sum

def header (r : Region) (s : State) := s.cursor == some r.site
def Inside (r : Region) (s : State) := ∃ c ∈ ports r, s.cursor = some c
def Edge (p : Program) (r : Region) (s t : State) :=
  Inside r s ∧ Step p s t ∧ Inside r t

private def writes (r : Region) : Op → Bool
  | .menu k _ => k == ⟨.f,1089⟩
  | .set k e =>
    (r.flags.contains k.index && k.bank == .f &&
      (e == .lit 1 || (r.site.scene == 7400 && e == .lit 2) ||
        (r.site.scene == 1503 && e == .bin .add (.read k) (.lit 1)))) ||
    (r.site.scene == 6428 && k.bank == .f && 1121 ≤ k.index && k.index ≤ 1124)
  | .dialog .. | .nameCheck .. => false
  | _ => true

def check (p : Program) (r : Region) : Bool :=
  (ports r).contains r.site && (ports r).all fun c =>
    (p.fetch c).any fun i => drops r c i.op && writes r i.op


variable {p : Program} {r : Region} {s t : State}

private theorem decode (ok : check p r = true) (edge : Edge p r s t) :
    ∃ c op a, s.cursor = some c ∧ execute p s c op a = some t ∧
      drops r c op = true ∧ writes r op = true := by
  obtain ⟨⟨c,m,h⟩,⟨a,run⟩,_⟩ := edge
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c m
  cases f : p.fetch c with
  | none => simp [f] at pass
  | some i =>
    exact ⟨c,i.op,a,h,by simpa [transition,h,f] using run,by simpa [f] using pass⟩

private theorem decrease (ok : check p r = true) (edge : Edge p r s t)
    (away : header r s = false) : rank r t < rank r s := by
  obtain ⟨c,op,a,cur,run,h,_⟩ := decode ok edge
  have ne : c ≠ r.site := by simpa [header,cur] using away
  apply execute_cases (motive := fun o _ u => drops r c o = true → rank r u < rank r s)
    run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  all_goals
    intros
    simp [drops,ne,rank,cur,title] at *
    try omega
  · split <;> simp <;> omega
  · cases s.stack <;> simp [title] <;> omega

/-- The non-header relation is nilpotent from each fixed control stack.
Even intermediate menus consume rank. -/
theorem avoid_bound (ok : check p r = true) {xs : List State}
    (path : Avoid (Edge p r) (header r) s xs t) (away : header r s = false) :
    xs.length + rank r t ≤ rank r s := by
  induction path with
  | nil => simp
  | cons e no _ ih =>
    have := decrease ok e away
    have := ih no
    rw [List.length_cons]
    omega

/-- At a menu boundary we observe the progress cells, not the overwritten
answer register or the animation scratch cells of subroutine 9071. -/
def view (r : Region) (s : State) := r.flags.map fun i => s.regs.read ⟨.f,i⟩

def Projected (p : Program) (r : Region) (x y : List Int) :=
  ∃ s t, Loop (Edge p r) (header r) s t ∧ view r s = x ∧ view r t = y

private def moves (r : Region) (x y : Int) : Prop :=
  y = x ∨ y = 1 ∨ (r.site.scene = 7400 ∧ y = 2)

private theorem transfer (ok : check p r = true) (normal : r.site.scene ≠ 1503)
    (edge : Edge p r s t) (j : Nat) (small : j < 1089) :
    moves r (s.regs.read ⟨.f,j⟩) (t.regs.read ⟨.f,j⟩) := by
  obtain ⟨c,op,a,_,run,_,h⟩ := decode ok edge
  obtain ⟨d,_,dst⟩ := edge.2.2
  apply execute_cases (motive := fun o _ u => writes r o = true → u.cursor = some d →
    moves r (s.regs.read ⟨.f,j⟩) (u.regs.read ⟨.f,j⟩)) run
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h dst
  all_goals intros
  all_goals dsimp only
  all_goals intros
  all_goals try exact .inl rfl
  all_goals try contradiction
  · rename_i k e w _
    simp only [Store.read_write]
    split
    · rename_i eq
      subst k
      simp [writes,normal,show ¬1121 ≤ j by omega] at w
      rcases w.2 with rfl | ⟨eq,rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨eq,rfl⟩)
    · exact .inl rfl
  · split <;> exact .inl rfl
  · cases st : s.stack <;> simp [st,title,moves] at *
  · rename_i k opts i _ w _
    have eq : k = ⟨.f,1089⟩ := eq_of_beq w
    simp [eq,Store.read_write,show j ≠ 1089 by omega,moves]

private inductive Changes (a : Region) : List Int → List Int → Prop where
  | nil : Changes a [] []
  | cons {x y xs ys} : moves a x y → Changes a xs ys → Changes a (x::xs) (y::ys)

private theorem changes (ok : check p r = true) (normal : r.site.scene ≠ 1503)
    (small : ∀ j ∈ r.flags, j < 1089) {x y} (e : Projected p r x y) :
    Changes r x y := by
  obtain ⟨s,t,⟨start,xs,path⟩,rfl,rfl⟩ := e
  clear start
  have point (j : Nat) (lt : j < 1089) :
      moves r (s.regs.read ⟨.f,j⟩) (t.regs.read ⟨.f,j⟩) := by
    induction path with
    | last a _ => exact transfer ok normal a j lt
    | cons a _ _ ih =>
      rcases ih with eq | b
      · rw [eq]; exact transfer ok normal a j lt
      · exact .inr b
  unfold view
  generalize r.flags = l at small ⊢
  induction l with
  | nil => exact .nil
  | cons j js ih =>
    exact .cons (point j (small j (by simp))) (ih fun k h => small k (by simp [h]))

private def remaining : List Int → Nat
  | [] => 0
  | x::xs => (if x = 1 then 0 else 1) + remaining xs

private theorem strict {x y} (h : Changes r x y) (binary : r.site.scene ≠ 7400) :
    x = y ∨ remaining y < remaining x := by
  induction h with
  | nil => exact .inl rfl
  | @cons a b xs ys ab _ ih =>
    simp only [remaining,List.cons.injEq]
    rcases ab with rfl | rfl | ⟨eq,_⟩
    · rcases ih with rfl | lt
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (by omega)
    · rcases ih with rfl | lt <;> by_cases ha : a = 1 <;> simp [ha] <;> omega
    · contradiction

/-- Powers up to and including the budget, with identity at every budget. -/
inductive Powers {α : Type} (L : α → α → Prop) : Nat → α → α → Prop where
  | refl (n x) : Powers L n x x
  | step {n x y z} : L x y → Powers L n y z → Powers L (n+1) x z

private theorem Powers.star {α : Type} {L : α → α → Prop} {n x y}
    (path : Powers L n x y) : Star L x y := by
  induction path with
  | refl => exact .refl _
  | step e _ ih => exact .step e ih

private theorem bounded {α : Type} {L : α → α → Prop} (μ : α → Nat)
    (lt : ∀ {x y}, L x y → x = y ∨ μ y < μ x) {x y n}
    (path : Star L x y) (le : μ x ≤ n) : Powers L n x y := by
  induction path generalizing n with
  | refl => exact .refl _ _
  | step a _ ih =>
    rcases lt a with rfl | h
    · exact ih le
    · cases n with
      | zero => omega
      | succ => exact .step a (ih (by omega))

private theorem twoTargets {α : Type} {L : α → α → Prop} (a b : α)
    (step : ∀ {x y}, L x y → x = y ∨ y = a ∨ y = b) {x y}
    (path : Star L x y) : Powers L 2 x y := by
  have tail {u v} (p : Star L u v) (start : u = a ∨ u = b) :
      u = v ∨ (L u v ∧ (v = a ∨ v = b)) := by
    induction p with
    | refl => exact .inl rfl
    | @step u w v h _ ih =>
      rcases step h with rfl | mid
      · exact ih start
      rcases ih mid with rfl | ⟨_,last⟩
      · exact .inr ⟨h,mid⟩
      · by_cases eq : u = v
        · exact .inl eq
        by_cases same : u = w
        · subst w; exact ih mid
        have : w = v := by
          rcases start with rfl | rfl <;> rcases mid with rfl | rfl <;>
            rcases last with rfl | rfl <;> first | rfl | contradiction | exact False.elim (same rfl) | exact False.elim (eq rfl)
        subst w
        exact .inr ⟨h,last⟩
  induction path with
  | refl => exact .refl _ _
  | step h p ih =>
    rcases step h with rfl | mid
    · exact ih
    rcases tail p mid with rfl | ⟨e,_⟩
    · exact .step h (.refl _ _)
    · exact .step h (.step e (.refl _ _))

def budget (a : Region) := if a.site.scene == 7400 then 2 else a.flags.length

/-- Exact star identity on the progress projection. This does not identify
full replay histories or discard a concrete continuation obligation. -/
theorem collapse (mem : r ∈ regions) (normal : r.site.scene ≠ 1503)
    (ok : check p r = true) {x y} :
    Star (Projected p r) x y ↔ Powers (Projected p r) (budget r) x y := by
  have valid : regions.all (fun a => a.flags.all (· < 1089) &&
      (a.site.scene != 7400 || a.flags == [621])) = true := by decide
  obtain ⟨sm,shape⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid r mem)
  have move := @changes p r ok normal (fun i m => of_decide_eq_true (List.all_eq_true.mp sm i m))
  constructor
  · intro path
    unfold budget
    split
    · rename_i h
      have one : r.flags = [621] := by simpa [eq_of_beq h] using shape
      apply twoTargets [1] [2] _ path
      intro u v e
      have a := move e
      have len : u.length = 1 := by
        obtain ⟨_,_,_,rfl,_⟩ := e
        simp [view,one]
      cases a with
      | nil => contradiction
      | cons ab rest =>
        cases rest with
        | nil => simp [moves] at ab; simp; rcases ab with rfl | rfl | ⟨_,rfl⟩ <;> simp
        | cons => simp at len
    · rename_i ne
      have bin : r.site.scene ≠ 7400 := by simpa using ne
      cases path with
      | refl => exact .refl _ _
      | step e rest =>
        apply bounded remaining (fun a => strict (move a) bin) (.step e rest)
        obtain ⟨_,_,_,rfl,_⟩ := e
        unfold view
        induction r.flags with
        | nil => exact Nat.le_refl _
        | cons _ _ ih => simp only [List.map_cons,remaining,List.length_cons]; split <;> omega
  · exact Powers.star

/-! Both retry components in 1503 implement the same protocol. Prepay one
increment at the header. After the third increment the secondary menu has
only two answers, so its apparent CFG edge back to the header is infeasible. -/
private inductive Phase where
  | out | base | pick | paid | test | third | either | one
  deriving DecidableEq

private def phase (c : Cursor) : Phase :=
  match c.pc with
  | 384 | 409 | 419 | 452 => .base
  | 385 | 420 => .pick
  | 386 | 390 | 391 | 392 | 393 | 421 | 437 | 438 | 439 | 440 => .paid
  | 394 | 441 => .test
  | 395 | 396 | 397 | 398 | 399 | 400 | 442 | 443 | 444 | 445 | 446 | 447 => .third
  | 401 | 448 => .either
  | 405 | 450 => .one
  | _ => .out

private def answer : Slot := ⟨.f,1089⟩
private def counter : Slot := ⟨.f,800⟩

private def protocol (c : Cursor) (op : Op) : Bool :=
  let dest := fun i => phase ⟨c.scene,i⟩
  let next := dest (c.pc+1)
  match op with
  | .nar _ => (phase c == .base && next == .pick) ||
      (phase c == .paid && next == .paid) || (phase c == .third && next == .third)
  | .go i => phase c == .base && dest i == .base
  | .menu k os => k == answer && ((phase c == .pick && next == .paid) ||
      (phase c == .third && next == .either && os.size == 2))
  | .set k e => phase c == .paid && next == .test && k == counter &&
      e == .bin .add (.read counter) (.lit 1)
  | .test e i =>
    (phase c == .paid && (next == .paid || next == .out) &&
      (dest i == .paid || dest i == .out)) ||
    (phase c == .test && next == .third && dest i == .base &&
      e == .bin .eq (.read counter) (.lit 3)) ||
    (phase c == .either && next == .out && dest i == .one &&
      e == .bin .eq (.read answer) (.lit 0)) ||
    (phase c == .one && next == .out && e == .bin .eq (.read answer) (.lit 1))
  | _ => false

private def valid (q : Phase) (s : Store) : Prop :=
  match q with
  | .out => False
  | .base | .pick => s.read counter ≠ 3
  | .either => s.read answer = 0 ∨ s.read answer = 1
  | .one => s.read answer = 1
  | _ => True

private def credit (q : Phase) (s : Store) : Int :=
  s.read counter + if q = .paid then 1 else 0

private theorem protocol_step {c d : Cursor} {a : Action} {o : Op}
    (ok : protocol c o = true) (run : execute p s c o a = some t)
    (dst : t.cursor = some d) (inside : phase d ≠ .out)
    (pre : valid (phase c) s.regs) :
    valid (phase d) t.regs ∧ credit (phase d) t.regs =
      credit (phase c) s.regs + if phase c = .pick then 1 else 0 := by
  cases o <;> simp [protocol] at ok
  all_goals cases a <;> simp [execute,guard,failure] at run
  all_goals try split at run
  all_goals cases run
  all_goals simp [title] at dst
  all_goals subst d
  case' test.advance.isTrue =>
    all_goals rcases ok with (((⟨⟨_,_ | _⟩,_ | _⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩)
  case' test.advance.isFalse =>
    rcases ok with (((⟨⟨_,_ | _⟩,_ | _⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩)
  case' menu => rcases ok with ⟨rfl, _ | _⟩
  case' nar => rcases ok with (_ | _) | _
  all_goals simp_all [valid,credit,Expr.eval,truth,Store.read_write,show counter ≠ answer by decide]
  all_goals omega

/-! In 4418 the structural back edge sets F406. On the next pass the
guard at 238 must fall through, so even a single return is impossible. -/
private def flag : Slot := ⟨.f,406⟩

private def openPc (i : Nat) := 238 < i && i != 241 && i != 242 && i != 273
private def marked (i : Nat) := i ≤ 238 || i == 273

private def barrier (c : Cursor) (op : Op) : Bool :=
  let n := c.pc+1
  match op with
  | .nar _ => openPc n || (marked n && marked c.pc) || c.pc == 241
  | .go i => openPc i || (marked i && marked c.pc)
  | .set k e => openPc n || (marked n && k == flag && e == .lit 1)
  | .test e i => openPc n && (openPc i ||
      (marked c.pc && e == .bin .eq (.read flag) (.lit 1)))
  | .menu .. => openPc n
  | _ => false

private def safe (i : Nat) (regs : Store) :=
  openPc i = true ∨ (marked i = true ∧ regs.read flag = 1)

private theorem barrier_step {c d : Cursor} {a : Action} {o : Op}
    (ok : barrier c o = true) (run : execute p s c o a = some t)
    (dst : t.cursor = some d) (pre : c.pc = 242 ∨ safe c.pc s.regs) :
    safe d.pc t.regs := by
  have forced (h : marked c.pc = true) : s.regs.read flag = 1 := by
    simp [safe,openPc,marked] at pre h
    omega
  have ne : c.pc ≠ 241 := by intro eq; simp [safe,eq,openPc,marked] at pre
  cases o <;> simp only [barrier,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  all_goals try contradiction
  all_goals cases a <;> simp [execute,guard,failure] at run
  all_goals try split at run
  all_goals cases run
  all_goals simp [title] at dst
  all_goals subst d
  case set =>
    rcases ok with h | ⟨⟨h,rfl⟩,rfl⟩
    · exact .inl h
    · exact .inr ⟨h,by simp [Store.read_write,Expr.eval]⟩
  case test.advance.isTrue =>
    rcases ok.2 with h | ⟨m,rfl⟩
    · exact .inl h
    · simp [Expr.eval,forced m,truth] at *
  case test.advance.isFalse => exact .inl ok.1
  case go =>
    rcases ok with h | ⟨h,m⟩
    · exact .inl h
    · exact .inr ⟨h,forced m⟩
  case nar =>
    rcases ok with (h | ⟨h,m⟩) | h
    · exact .inl h
    · exact .inr ⟨h,forced m⟩
    · contradiction
  case menu => exact .inl ok

private def reset (p : Program) (a : Region) :=
  2 ≤ a.site.pc &&
  (p.fetch ⟨1503,a.site.pc-2⟩).map Instr.op == some (.set counter (.lit 0)) &&
  ((p.fetch ⟨1503,a.site.pc-1⟩).any fun i => i.op matches .nar _)

def certify (prog : Program) (a : Region) :=
  check prog a && ((a.site.scene != 1503 || reset prog a && (ports a).all fun c =>
    phase c != .out && (phase c == .pick) == (c == a.site) &&
    (prog.fetch c).any fun i => protocol c i.op) &&
    (a.site.scene != 4418 || (ports a).all fun c =>
      (prog.fetch c).any fun i => barrier c i.op))

private theorem info (ok : certify p r = true) (retry : r.site.scene = 1503)
    {c : Cursor} (m : c ∈ ports r) :
    phase c ≠ .out ∧ (phase c = .pick ↔ c = r.site) ∧
      ((p.fetch c).any fun i => protocol c i.op) = true := by
  simp [certify,retry] at ok
  obtain ⟨⟨out,eq⟩,pass⟩ := ok.2.2 c m
  have iff : (phase c == .pick) = true ↔ (c == r.site) = true := by rw [eq]
  exact ⟨out,by simpa using iff,pass⟩

private def phaseAt (s : State) := (s.cursor.map phase).getD .out

private theorem charge (ok : certify p r = true) (retry : r.site.scene = 1503)
    (edge : Edge p r s t) (pre : valid (phaseAt s) s.regs) :
    valid (phaseAt t) t.regs ∧ credit (phaseAt t) t.regs =
      credit (phaseAt s) s.regs + if header r s then 1 else 0 := by
  obtain ⟨⟨c,m,src⟩,⟨a,run⟩,⟨d,n,dst⟩⟩ := edge
  obtain ⟨_,pick,pass⟩ := info ok retry m
  cases f : p.fetch c with
  | none => simp [f] at pass
  | some i =>
    have ex : execute p s c i.op a = some t := by simpa [transition,src,f] using run
    simp [phaseAt,src] at pre
    simpa [phaseAt,dst,src,pick,header] using
      protocol_step (by simpa [f] using pass) ex dst (info ok retry n).1 pre

private theorem increment (ok : certify p r = true) (retry : r.site.scene = 1503)
    (h : Loop (Edge p r) (header r) s t) (lt : s.regs.read counter < 3) :
    t.regs.read counter = s.regs.read counter + 1 ∧ t.regs.read counter ≠ 3 := by
  have hit {u v xs} (path : Hit (Edge p r) (header r) u xs v)
      (pre : valid (phaseAt u) u.regs) :
      valid (phaseAt v) v.regs ∧ credit (phaseAt v) v.regs =
        credit (phaseAt u) u.regs + if header r u then 1 else 0 := by
    induction path with
    | last e _ => exact charge ok retry e pre
    | cons e no _ ih =>
      obtain ⟨post,eq⟩ := charge ok retry e pre
      simpa [no,eq] using ih post
  obtain ⟨start,_,path⟩ := h
  have pick : phase r.site = .pick := (info ok retry
    (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)).2.1.mpr rfl
  have hs : phaseAt s = .pick := by simp [phaseAt,eq_of_beq start,pick]
  have ht : phaseAt t = .pick := by simp [phaseAt,eq_of_beq path.ends,pick]
  have effect := hit path (by simp [hs,valid]; omega)
  simpa [hs,ht,credit,valid,start,and_comm] using effect

/-- From the initialized counter, at most two full-state first returns,
including paths through any in-component secondary menu. -/
theorem retry_collapse (ok : certify p r = true) (retry : r.site.scene = 1503)
    (zero : s.regs.read ⟨.f,800⟩ = 0) :
    Star (Loop (Edge p r) (header r)) s t ↔ Powers (Loop (Edge p r) (header r)) 2 s t := by
  constructor
  · intro path
    change s.regs.read counter = 0 at zero
    suffices ∀ {n : Nat}, s.regs.read counter + n = (2 : Int) → s.regs.read counter < 3 →
        Powers (Loop (Edge p r) (header r)) n s t from this (by omega) (by omega)
    clear zero
    intro n eq lt
    induction path generalizing n with
    | refl => exact .refl _ _
    | step e _ ih =>
      have := increment ok retry e lt
      cases n with
      | zero => omega
      | succ => exact .step e (ih (by omega) (by omega))
  · exact Powers.star

theorem initialized (ok : certify p r = true) (retry : r.site.scene = 1503)
    (src : s.cursor = some ⟨1503,r.site.pc-2⟩) :
    ∃ u, AutoDag.Segment p s 2 u ∧ header r u = true ∧ u.regs.read ⟨.f,800⟩ = 0 := by
  simp [certify,retry,reset] at ok
  obtain ⟨⟨le,init⟩,line⟩ := ok.2.1
  cases f : p.fetch ⟨1503,r.site.pc-2⟩ with
  | none => simp [f] at init
  | some i =>
    simp [f] at init
    cases g : p.fetch ⟨1503,r.site.pc-1⟩ with
    | none => simp [g] at line
    | some j =>
      let v := { s with cursor := some ⟨1503,r.site.pc-1⟩, regs := s.regs.write counter 0 }
      refine ⟨{ v with cursor := some r.site },.cons (u := v) ?_ (.cons ?_ (.nil _)),
        by simp [header],by simp [v,counter,Store.read_write]⟩
      · simp [transition,src,f,init,execute,Expr.eval,v,show r.site.pc-2+1 = r.site.pc-1 by omega]
      · cases h : j.op <;> simp [g,h] at line
        simp [transition,v,g,h,execute,show r.site.pc-1+1 = r.site.pc by omega]
        rw [← retry]

theorem no_return (ok : certify p r = true) (site : r.site = ⟨4418,242⟩) :
    ¬ Loop (Edge p r) (header r) s t := by
  let P := fun u : State => ∃ d : Cursor, u.cursor = some d ∧ safe d.pc u.regs
  have step {u v} (e : Edge p r u v) (pre : header r u = true ∨ P u) : P v := by
    obtain ⟨⟨c,m,src⟩,⟨a,run⟩,⟨d,_,dst⟩⟩ := e
    have passed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    simp [site] at passed
    have h := passed c m
    cases f : p.fetch c with
    | none => simp [f] at h
    | some i =>
      have ex : execute p u c i.op a = some v := by simpa [transition,src,f] using run
      refine ⟨d,dst,barrier_step (by simpa [f] using h) ex dst ?_⟩
      simp [P,header,src,site] at pre
      rcases pre with rfl | h
      · exact .inl rfl
      · exact .inr h
  have finish {u v xs} (path : Hit (Edge p r) (header r) u xs v)
      (pre : header r u = true ∨ P u) : P v := by
    induction path with
    | last e _ => exact step e pre
    | cons e _ _ ih => exact ih (.inr (step e pre))
  rintro ⟨start,_,path⟩
  have := finish path (.inl start)
  simp [P,eq_of_beq path.ends,site,safe,openPc,marked] at this

set_option maxHeartbeats 3000000 in
theorem checked : regions.all (certify Generated.program) = true := by decide +kernel

/-- Every listed region has a finite non-header part and a bounded
first-return star, on full states for retries and on progress otherwise. -/
theorem classified (mem : r ∈ regions) :
    (∀ {u v xs}, Avoid (Edge Generated.program r) (header r) u xs v →
      header r u = false → xs.length + rank r v ≤ rank r u) ∧
    (if r.site.scene = 1503 then
      ∀ {u v : State}, u.regs.read ⟨.f,800⟩ = 0 →
        (Star (Loop (Edge Generated.program r) (header r)) u v ↔
          Powers (Loop (Edge Generated.program r) (header r)) 2 u v)
    else ∀ {x y}, Star (Projected Generated.program r) x y ↔
        Powers (Projected Generated.program r) (budget r) x y) := by
  have ok := List.all_eq_true.mp checked r mem
  have h := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨fun path away => avoid_bound h path away,?_⟩
  split
  · exact fun z => retry_collapse ok (by assumption) z
  · exact collapse mem (by assumption) h

end Clannad.KleeneLoop.MenuCycles
