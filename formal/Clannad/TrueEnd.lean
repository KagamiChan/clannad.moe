import Clannad.GlobalInvariants

namespace Clannad.Verify.TrueEnd
open GlobalInvariants

abbrev g (i : Nat) : Slot := ⟨.g,i⟩
abbrev here (i : Nat) : Cursor := ⟨6803,i⟩

structure Cell where
  extra : Int
  repeatFlag : Int
  ending : Int
  finalFlag : Int
  achievement : Int
  count : Int
  deriving DecidableEq, Repr

def read (r : Store) : Cell :=
  ⟨r.read (g 34),r.read (g 43),r.read (g 44),r.read (g 45),r.read (g 116),r.read (g 123)⟩

def Cell.clear (x : Cell) := {x with repeatFlag := 1}
def Cell.grant (x : Cell) :=
  {x.clear with ending := 1, achievement := 1, count := if x.achievement = 0 then x.count + 1 else x.count}
def Cell.finish (x : Cell) :=
  if x.extra = 0 then x.grant else {x.grant with finalFlag := 1}

variable {p : Program} {s t u : State} {w v : List (Nat × Cell)}

/-- Order ideals of the two prerequisite chains, including transient VM states. -/
def Ordered (x : Cell) :=
  0 ≤ x.finalFlag ∧ x.finalFlag ≤ x.extra ∧ x.extra ≤ 1 ∧
  x.finalFlag ≤ x.achievement ∧ x.achievement ≤ x.ending ∧ x.ending ≤ x.repeatFlag ∧ x.repeatFlag ≤ 1

/-- A finite spine. Each link specifies *all* legal actions. The list records
exactly the optional title exits in order, with their persistent observations. -/
inductive Span (p : Program) : State → State → List (Nat × Cell) → Prop where
  | stop (s) : Span p s s []
  | step {s t u w} (live : s.cursor ≠ none)
      (edge : ∀ a, transition p s a = if a = .advance then some t else none)
      (keep : Ordered (read s.regs) → Ordered (read t.regs))
      (tail : Span p t u w) : Span p s u w
  | window {s t u w pc} (pos : s.cursor = some (here pc))
      (edge : ∀ a, transition p s a = if a = .advance then some t else
        if a = .interrupt then some (title p s) else none)
      (keep : s.regs = t.regs) (tail : Span p t u w) : Span p s u ((pc,read (title p s).regs)::w)

theorem Span.trans (h : Span p s t w) (k : Span p t u v) : Span p s u (w ++ v) := by
  induction h with
  | stop => exact k
  | step l e keep _ ih => exact .step l e keep (ih k)
  | window l e keep _ ih => exact .window l e keep (ih k)

theorem redraw (mode : p.mode = g 1007) (s : State) : read (title p s).regs = read s.regs := by
  simp [read,title,titleUpdate_read_ne (p := p) (r := g 34) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := g 43) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := g 44) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := g 45) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := g 116) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := g 123) (by rw [mode]; decide),g,Store.read_persistent]

private structure Frame where
  c : Cursor
  stack : List Cursor := []
  on : Bool := true
  deriving DecidableEq

private def Frame.fill (f : Frame) (s : State) : State :=
  {s with cursor := some f.c, stack := f.stack ++ s.stack, syscomEnabled := f.on}

private def Frame.next (f : Frame) := {f with c := {f.c with pc := f.c.pc+1}}

/-- Only control and interruptibility matter between flag writes.
A return cannot consume a frame supplied by the caller. -/
private def move (f : Frame) : Op → Option (Frame × Bool)
  | .nar _ => if f.c.scene = 6803 then some (f.next,f.on) else none
  | .event _ => some (f.next,false)
  | .syscom b => some ({f.next with on := b},false)
  | .call sc pc => some (⟨⟨sc,pc⟩,f.next.c::f.stack,f.on⟩,false)
  | .ret => match f.stack with
    | [] => none
    | d::ds => some (⟨d,ds,f.on⟩,false)
  | _ => none

private theorem move_sound {f d : Frame} {b : Bool} {i : Instr}
    (fetch : p.fetch f.c = some i) (ok : move f i.op = some (d,b)) (s : State) :
    (b = true → f.c.scene = 6803) ∧
    ∀ a, transition p (f.fill s) a = if a = .advance then some (d.fill s) else
      if b && a == .interrupt then some (title p (f.fill s)) else none := by
  cases i with
  | mk l op =>
    cases op <;> simp [move] at ok <;> (try split at ok <;> simp_all only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq])
    all_goals obtain ⟨_,_⟩ := ok <;> try (rename_i h; obtain ⟨_,_⟩ := h)
    all_goals subst_vars <;> simp_all [Frame.fill,Frame.next,transition] <;> intro a <;> cases a <;> simp_all [execute,guard]
    cases f.on <;> rfl

private def walk (p : Program) : Nat → Frame → Option (Frame × List Nat)
  | 0, f => some (f,[])
  | n+1, f => do
    let (d,b) ← move f (← p.fetch f.c).op
    let (z,xs) ← walk p n d
    return (z,if b then f.c.pc::xs else xs)

def windows (xs : List Nat) (x : Cell) := xs.map (·,x)

private theorem walk_sound (mode : p.mode = g 1007) {n : Nat} {f z : Frame} {xs : List Nat}
    (ok : walk p n f = some (z,xs)) (s : State) :
    Span p (f.fill s) (z.fill s) (windows xs (read s.regs)) := by
  induction n generalizing f xs with
  | zero => simp [walk] at ok; obtain ⟨rfl,rfl⟩ := ok; exact .stop _
  | succ n ih =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨i,fetch,⟨d,b⟩,mv,⟨y,ys⟩,run,eq⟩ := ok
    cases eq
    obtain ⟨sc,edge⟩ := move_sound fetch mv s
    cases b with
    | false => exact .step (t := d.fill s) (by simp [Frame.fill]) (by simpa using edge) id (ih run)
    | true =>
      have pos : (f.fill s).cursor = some (here f.c.pc) := by simp [Frame.fill,here,← sc rfl]
      simpa only [redraw mode,windows,Frame.fill,List.map_cons] using
        Span.window (t := d.fill s) pos (by simpa using edge) rfl (ih run)

def entryPCs := (List.range 25).filter fun i => ![0,5,14].contains i
def prePCs := (List.range' 32 54).filter fun i => ![38,50,55,61,74,85].contains i
def clearPCs := (List.range' 88 117).filter fun i => ![88,89,95,111,112,154,175,176,204].contains i
def grantPCs := (List.range' 217 134).filter fun i => ![217,220,282,283,350].contains i

private def segment (p : Program) (a b steps : Nat) (xs : List Nat) (on := true) (out := true) :=
  decide (walk p steps {c := here a, on} = some ({c := here b,on := out},xs))

private def eqTest (r : Slot) (n : Int) (pc : Nat) := Op.test (.bin .eq (.read r) (.lit n)) pc
private def put (i : Nat) (n : Int := 1) := Op.set (g i) (.lit n)
private def choice : Slot := ⟨.f,1089⟩

private def keyOps : List (Cursor × Op) := [
  (here 25,eqTest (g 43) 1 32),
  (here 26,.menu choice #[⟨49,some 19138860⟩,⟨50,some 19138870⟩]),
  (here 27,eqTest choice 0 29),(here 28,.go 32),(here 29,eqTest choice 1 32),
  (here 31,.jump 6802 0),
  (here 86,.call 9081 1),(⟨9081,1⟩,.syscom false),(⟨9081,2⟩,.event .movie),
  (⟨9081,3⟩,.syscom true),(⟨9081,4⟩,.ret),(here 87,put 43),
  (here 206,put 44),(here 207,eqTest (g 116) 0 210),(here 208,put 116),
  (here 209,.set (g 123) (.bin .add (.read (g 123)) (.lit 1))),
  (here 210,eqTest (g 123) 21 212),(here 211,put 102),(here 212,eqTest (g 34) 0 217),
  (here 213,put 1004),(here 214,put 1005),(here 215,put 1006 2),(here 216,.returnmenu),
  (here 375,put 45),(here 376,put 1004 2),(here 377,put 1005),(here 378,put 1006 2),
  (here 379,.returnmenu),(⟨6802,2996⟩,put 34)]

private def matchesOps (p : Program) :=
  keyOps.all fun (c,o) => (p.fetch c).map Instr.op == some o

private def promoEq : DecidableEq Promotion := fun | ⟨a,b,c⟩,⟨d,e,f⟩ => decidable_of_iff (a = d ∧ b = e ∧ c = f) (by simp)
attribute [local instance] promoEq

def scene (p : Program) :=
  matchesOps p && p.mode == g 1007 && decide (p.promotions = Generated.program.promotions) &&
  segment p 0 25 25 entryPCs && segment p 30 31 1 [] &&
  segment p 32 87 59 prePCs && segment p 88 206 122 clearPCs &&
  segment p 217 375 179 grantPCs &&
  segment p 0 25 25 [] false false && segment p 30 31 1 [] false false &&
  segment p 32 87 59 [] false

def loc (s : State) (pc : Nat) := {s with cursor := some (here pc)}

private theorem segment_sound {a b n : Nat} {xs : List Nat} (mode : p.mode = g 1007)
    (h : segment p a b n xs = true) (s : State) (on : s.syscomEnabled = true) :
    Span p (loc s a) (loc s b) (windows xs (read s.regs)) := by
  simpa [Frame.fill,loc,← on] using walk_sound mode (of_decide_eq_true h) s

private theorem hop {pc : Nat} {o : Op} (ok : matchesOps p = true)
    (member : (here pc,o) ∈ keyOps)
    (edge : ∀ a, execute p (loc s pc) (here pc) o a = if a = .advance then some t else none)
    (keep : Ordered (read s.regs) → Ordered (read t.regs) := by exact id) :
    Span p (loc s pc) t [] := by
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp (eq_of_beq (List.all_eq_true.mp ok _ member))
  exact .step (by simp [loc]) (by simpa [transition,loc,f,e] using edge) keep (.stop _)

private def setReg (s : State) (i : Nat) (n : Int := 1) := {s with regs := s.regs.write (g i) n}

private theorem assign (ok : matchesOps p = true) (s : State) (pc i : Nat) (n : Int := 1)
    (mem : (here pc,put i n) ∈ keyOps := by decide)
    (keep : Ordered (read s.regs) → Ordered (read (setReg s i n).regs) := by
      simp [Ordered,read,setReg,g,Store.read_write] <;> omega) :
    Span p (loc s pc) (loc (setReg s i n) (pc+1)) [] :=
  hop ok mem (by intro a; cases a <;> rfl) keep

private theorem test (ok : matchesOps p = true) (s : State) (pc : Nat) (r : Slot) (n : Int) (dst : Nat)
    (mem : (here pc,eqTest r n dst) ∈ keyOps := by decide) :
    Span p (loc s pc) (loc s (if s.regs.read r = n then pc+1 else dst)) [] :=
  hop ok mem (by intro a; cases a <;> simp [execute,eqTest,Expr.eval,truth,loc,here] <;> split <;> simp_all)

private theorem back (mode : p.mode = g 1007) (ok : matchesOps p = true) (s : State) (pc : Nat)
    (mem : (here pc,Op.returnmenu) ∈ keyOps := by decide) :
    Span p (loc s pc) (title p s) [] :=
  hop ok mem (by intro a; cases a <;> rfl) (by rw [redraw mode]; exact id)

private def award (s : State) :=
  if s.regs.read (g 116) = 0 then setReg (setReg s 116) 123 (s.regs.read (g 123) + 1) else s

private theorem award_span (ok : matchesOps p = true) (s : State) (endingBit : s.regs.read (g 44) = 1) :
    Span p (loc s 207) (loc (award s) 210) [] := by
  have start := test ok s 207 (g 116) 0 210
  by_cases h : s.regs.read (g 116) = 0 <;> simp [award,h] at start ⊢
  · exact start.trans ((assign ok s 208 116 (keep := by simp [Ordered,read,setReg,g,Store.read_write] at *; omega)).trans
      (hop (pc := 209) (s := setReg s 116) (o := .set (g 123) (.bin .add (.read (g 123)) (.lit 1)))
        ok (by decide) (by intro a; cases a <;> simp [execute,loc,setReg,Expr.eval,Store.read_write,g,here])
        (by simp [loc,Ordered,read,setReg,g,Store.read_write])))
  · exact start

private def aggregate (s : State) :=
  if s.regs.read (g 123) = 21 then setReg s 102 else s

private theorem aggregate_span (ok : matchesOps p = true) (s : State) :
    Span p (loc s 210) (loc (aggregate s) 212) [] := by
  have start := test ok s 210 (g 123) 21 212
  by_cases h : s.regs.read (g 123) = 21 <;> simp [aggregate,h] at start ⊢
  · exact start.trans (assign ok s 211 102)
  · exact start

private def granted (s : State) := aggregate (award (setReg (setReg s 43) 44))

private theorem grant_eq (s : State) (bit : s.regs.read (g 116) = 0 ∨ s.regs.read (g 116) = 1) :
    read (granted s).regs = (read s.regs).grant ∧ (granted s).syscomEnabled = s.syscomEnabled ∧
    (granted s).regs.read (g 1007) = s.regs.read (g 1007) := by
  rcases bit with h|h <;> simp [granted,aggregate,award,setReg,Store.read_write,read,Cell.grant,
    Cell.clear,g,show s.regs.read ⟨.g,116⟩ = _ from h] <;> split <;> simp [Store.read_write] <;> exact h

private def close (s : State) (n : Int) := setReg (setReg (setReg s 1004 n) 1005) 1006 2

private theorem promote (mode : p.mode = g 1007) (pr : p.promotions = Generated.program.promotions)
    (s : State) (m : s.regs.read (g 1007) = 2 ∨ s.regs.read (g 1007) = 3)
    (f : s.regs.read (g 45) = 1) : (title p s).regs.read (g 1007) = 3 := by
  rcases m with h|h <;> simp [title,titleUpdate,mode,pr,Generated.program,← Array.foldl_toList,
    Expr.eval,truth,Store.read_persistent,Store.read_write,g,
    show s.regs.read ⟨.g,1007⟩ = _ from h,show s.regs.read ⟨.g,45⟩ = 1 from f]

def ready (s : State) := {s with syscomEnabled := true}
def enabled (s : State) (xs : List Nat) := if s.syscomEnabled then xs else []

private theorem early {a b n : Nat} {xs : List Nat} (mode : p.mode = g 1007)
    (yes : segment p a b n xs = true) (no : segment p a b n [] false false = true) (s : State) :
    Span p (loc s a) (loc s b) (windows (enabled s xs) (read s.regs)) := by
  cases h : s.syscomEnabled with
  | true => simpa [enabled,h] using segment_sound mode yes s h
  | false => simpa [Frame.fill,loc,enabled,h] using walk_sound mode (of_decide_eq_true no) s

private theorem ending (ok : scene p = true) (s : State) (on : s.syscomEnabled = true)
    (got : s.regs.read (g 116) = 1) :
    ∃ r t, Span p (loc s 212) (loc r (if s.regs.read (g 34) = 0 then 216 else 379))
        (windows (if s.regs.read (g 34) = 0 then [] else grantPCs) (read s.regs)) ∧
      Span p (loc r (if s.regs.read (g 34) = 0 then 216 else 379)) t [] ∧ t.cursor = none ∧
      read t.regs = (if s.regs.read (g 34) = 0 then read s.regs else {read s.regs with finalFlag := 1}) ∧
      (s.regs.read (g 34) ≠ 0 → (s.regs.read (g 1007) = 2 ∨ s.regs.read (g 1007) = 3) →
        t.regs.read (g 1007) = 3) := by
  simp only [scene,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨ops,mode,pr,_,_,_,_,long,_⟩ := ok
  have start := test ops s 212 (g 34) 0 217
  by_cases h : s.regs.read (g 34) = 0 <;> simp only [h,↓reduceIte] at start ⊢
  · refine ⟨close s 1,_,?_,back mode ops _ 216,rfl,?_,by simp⟩
    · exact start.trans ((assign ops s 213 1004).trans ((assign ops _ 214 1005).trans
        (assign ops _ 215 1006 2)))
    · rw [redraw mode]; simp [close,setReg,read,g,Store.read_write]
  · refine ⟨close (setReg s 45) 2,_,?_,back mode ops _ 379,rfl,?_,?_⟩
    · have last := (assign ops s 375 45 (keep := by
        simp [Ordered,read,setReg,g,Store.read_write] at got h ⊢; omega)).trans ((assign ops _ 376 1004 2).trans
        ((assign ops _ 377 1005).trans (assign ops _ 378 1006 2)))
      simpa using start.trans ((segment_sound mode long s on).trans last)
    · rw [redraw mode]; simp [close,setReg,read,g,Store.read_write]
    · intro _ m
      exact promote mode pr _ (by simpa [close,setReg,g,Store.read_write] using m)
        (by simp [close,setReg,g,Store.read_write])

def exits (s : State) :=
  let x := read s.regs
  windows (enabled s prePCs) x ++ (windows clearPCs x.clear ++
    windows (if x.extra = 0 then [] else grantPCs) x.grant)

/-- Both paths join at 32. The grant block is atomic with respect to
interrupts. The long path has a second interruptible epilogue before G45. -/
theorem outcome (ok : scene p = true) (s : State)
    (bit : s.regs.read (g 116) = 0 ∨ s.regs.read (g 116) = 1) :
    ∃ r t, Span p (loc s 32) (loc r (if s.regs.read (g 34) = 0 then 216 else 379)) (exits s) ∧
      Span p (loc r (if s.regs.read (g 34) = 0 then 216 else 379)) t [] ∧ t.cursor = none ∧
      read t.regs = (read s.regs).finish ∧
      (s.regs.read (g 34) ≠ 0 → (s.regs.read (g 1007) = 2 ∨ s.regs.read (g 1007) = 3) →
        t.regs.read (g 1007) = 3) := by
  obtain ⟨eq,on,m⟩ := grant_eq (ready s) bit
  obtain ⟨r,t,path,ret,idle,out,promo⟩ := ending ok _ (on.trans rfl) (congrArg Cell.achievement eq)
  have extra := congrArg Cell.extra eq
  change (granted (ready s)).regs.read (g 34) = s.regs.read (g 34) at extra
  rw [extra,eq] at path out
  rw [extra] at ret
  rw [extra,m] at promo
  refine ⟨r,t,?_,ret,idle,out,promo⟩
  simp only [scene,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨ops,mode,_,_,_,yes,middle,_,_,_,no⟩ := ok
  have first : Span p (loc s 32) (loc (ready s) 87) (windows (enabled s prePCs) (read s.regs)) := by
    cases e : s.syscomEnabled with
    | true => simpa [enabled,e,show ready s = s by simp [ready,← e]] using segment_sound mode yes s e
    | false => simpa [Frame.fill,enabled,e,loc,ready] using walk_sound mode (of_decide_eq_true no) s
  have mid := segment_sound mode middle (setReg (ready s) 43) rfl
  have clear : read (setReg (ready s) 43).regs = (read s.regs).clear := by
    simp [read,setReg,ready,Cell.clear,g,Store.read_write]
  rw [clear] at mid
  exact first.trans ((assign ops (ready s) 87 43).trans (mid.trans
    ((assign ops _ 206 44).trans ((award_span ops _ (by simp [setReg,Store.read_write])).trans ((aggregate_span ops _).trans path)))))

theorem entry (ok : scene p = true) (s : State) :
    Span p (loc s 0) (loc s (if s.regs.read (g 43) = 1 then 26 else 32))
      (windows (enabled s entryPCs) (read s.regs)) := by
  simp only [scene,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨ops,mode,_,yes,_,_,_,_,no,_⟩ := ok
  simpa using (early mode yes no s).trans (test ops s 25 (g 43) 1 32)

def chosen (s : State) (i : Nat) := {s with regs := s.regs.write choice i}

theorem menu (ok : scene p = true) (s : State) (a : Action) :
    transition p (loc s 26) a = match a with
    | .choose i => if i < 2 then some (loc (chosen s i) 27) else none
    | .interrupt => if s.syscomEnabled then some (title p s) else none
    | _ => none := by
  simp only [scene,Bool.and_eq_true,and_assoc] at ok
  have mem : (here 26,Op.menu choice #[⟨49,some 19138860⟩,⟨50,some 19138870⟩]) ∈ keyOps := by decide
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp (eq_of_beq (List.all_eq_true.mp ok.1 _ mem))
  cases a <;> simp [transition,loc,f,e,execute,guard,chosen,here] <;> split <;> rfl

def detour (s : State) := {chosen s 1 with cursor := some ⟨6802,0⟩}

theorem dispatch (ok : scene p = true) (s : State) :
    Span p (loc (chosen s 0) 27) (loc (chosen s 0) 32) [] ∧
    Span p (loc (chosen s 1) 27) (detour s) [] := by
  simp only [scene,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨ops,mode,_,_,yes,_,_,_,_,no,_⟩ := ok
  have a := test ops (chosen s 0) 27 choice 0 29
  have b := test ops (chosen s 1) 27 choice 0 29
  have c := test ops (chosen s 1) 29 choice 1 32
  simp [chosen,Store.read_write] at a b c
  have d : Span p (loc (chosen s 1) 30) (loc (chosen s 1) 31) [] := by
    simpa [enabled,windows] using early mode yes no (chosen s 1)
  exact ⟨a.trans (hop (pc := 28) (o := .go 32) ops (by decide) (by intro z; cases z <;> rfl)),
    b.trans (c.trans (d.trans (hop (o := .jump 6802 0) ops (by decide) (by intro z; cases z <;> rfl))))⟩

theorem mode_eq (ok : scene p = true) : p.mode = g 1007 := by
  simp only [scene,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  exact ok.2.1

theorem chosen_read (s : State) (i : Nat) : read (chosen s i).regs = read s.regs := by
  simp [read,chosen,Store.read_write,g,choice]

end Clannad.Verify.TrueEnd
