import Clannad.KleeneLoop

namespace Clannad.KleeneLoop.Scene1503
open Generated

/-! The second retry menu of scene 1503. Choosing answer 1 increments f800.
    An increment to 3 transfers to a different menu instead of returning. -/
private def pos (pc : Nat) : Cursor := ⟨1503,pc⟩
private def counter : Slot := ⟨.f,800⟩
private def answer : Slot := ⟨.f,1089⟩

private def rows : List (Nat × Op) := [
  (419,.nar (some 4075300)),
  (420,.menu answer #[⟨1316,some 4075320⟩,⟨1317,some 4075330⟩,⟨1318,some 4075340⟩]),
  (421,.test (.bin .eq (.read answer) (.lit 0)) 437),
  (437,.test (.bin .eq (.read answer) (.lit 1)) 453),
  (438,.nar (some 4075500)),
  (439,.nar (some 4075510)),
  (440,.set counter (.bin .add (.read counter) (.lit 1))),
  (441,.test (.bin .eq (.read counter) (.lit 3)) 452),
  (452,.go 419)]

def check (p : Program) := rows.all fun (pc,op) =>
  (p.fetch (pos pc)).map Instr.op == some op

theorem checked : check program = true := by decide +kernel

def Inside (s : State) := ∃ pc op, (pc,op) ∈ rows ∧ s.cursor = some (pos pc)
def Edge (s t : State) := Inside s ∧ Step program s t ∧ Inside t
def header (s : State) := s.cursor == some (pos 420)
def count (s : State) := s.regs.read counter

/-- Prepay the increment upon leaving the menu, consume it at the write. -/
private def credit (s : State) : Int :=
  count s + if s.cursor.any (fun c => 421 ≤ c.pc && c.pc ≤ 440) then 1 else 0

private def passed (s : State) : Prop :=
  s.cursor.any (fun c => c.pc == 452 || c.pc == 419 || c.pc == 420) = true →
    count s ≠ 3

private theorem fetch {pc op} (row : (pc,op) ∈ rows) :
    (program.fetch (pos pc)).map Instr.op = some op :=
  eq_of_beq (List.all_eq_true.mp checked (pc,op) row)

private theorem control {t : State} (h : Inside t) :
    t.cursor.any (fun c => rows.any (fun r => r.1 == c.pc)) = true := by
  obtain ⟨pc,op,r,c⟩ := h
  rw [c]
  exact List.any_eq_true.mpr ⟨(pc,op),r,beq_self_eq_true _⟩

private theorem effect {s t : State} (e : Edge s t) (pre : passed s ∨ header s = true) :
    credit t = credit s + (if header s then 1 else 0) ∧ passed t := by
  obtain ⟨⟨pc,op,row,c⟩,⟨a,h⟩,inside⟩ := e
  have accept := control inside
  have f := fetch row
  cases hf : program.fetch (pos pc) with
  | none => simp [hf] at f
  | some i =>
    simp [hf] at f
    simp only [transition,c,hf,Option.bind_eq_bind,Option.bind,f] at h
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
    rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals cases a <;> simp [execute,guard,failure,Expr.eval,truth] at h
    all_goals try split at h
    all_goals cases h
    all_goals simp [title,pos,rows] at accept
    all_goals simp [credit,count,passed,header,c,pos,Store.read_write,
      show counter ≠ answer by decide] at pre ⊢
    all_goals assumption

variable {s t : State}

private theorem hit_effect {xs : List State} (h : Hit Edge header s xs t)
    (pre : passed s ∨ header s = true) :
    credit t = credit s + (if header s then 1 else 0) ∧ passed t := by
  induction h with
  | last e _ => exact effect e pre
  | cons e no _ ih =>
    obtain ⟨step,post⟩ := effect e pre
    obtain ⟨tail,last⟩ := ih (.inl post)
    exact ⟨by simpa [no,step] using tail,last⟩

private theorem at_header (h : header s = true) :
    credit s = count s ∧ (passed s ↔ count s ≠ 3) := by
  have c := eq_of_beq h
  simp [credit,passed,c,pos]

theorem increment (h : Loop Edge header s t) :
    count t = count s + 1 ∧ count t ≠ 3 ∧ header t = true := by
  obtain ⟨start,_,path⟩ := h
  obtain ⟨eq,post⟩ := hit_effect path (.inr start)
  have last := path.ends
  rw [(at_header last).1,(at_header start).1,if_pos start] at eq
  exact ⟨eq,(at_header last).2.mp post,last⟩

/-- A return chain starting below the threshold stays strictly below it. -/
theorem star_bound (path : Star (Loop Edge header) s t) (start : count s < 3) :
    count t < 3 ∧ count s ≤ count t := by
  induction path with
  | refl => exact ⟨start,by omega⟩
  | step h _ ih =>
    obtain ⟨a,b,_⟩ := increment h
    have := ih (by omega)
    omega

theorem return_bound {blocks : List (List State)} {tail : List State}
    (f : Factors Edge header s blocks tail t) (hs : header s = true) (start : count s < 3) :
    count s + blocks.length ≤ 2 := by
  induction f with
  | exit => simp; omega
  | visit h _ ih =>
    obtain ⟨a,b,last⟩ := increment ⟨hs,_,h⟩
    have := ih last (by omega)
    rw [List.length_cons]
    omega

def atPC (s : State) (pc : Nat) := { s with cursor := some (pos pc) }
def selected (s : State) := { s with regs := s.regs.write answer 1 }
def increased (s : State) :=
  { s with regs := s.regs.write counter (count s + 1) }

/-- The zero-counter premise of collapse follows from the actual entry
    instructions, independently of the incoming store and caller. -/
theorem initialized (s : State) :
    ∃ u, AutoDag.Segment program (atPC s 418) 2 u ∧ header u = true ∧ count u = 0 := by
  let cleared := { s with regs := s.regs.write counter 0 }
  have init : program.fetch (pos 418) = some ⟨1306,.set counter (.lit 0)⟩ := by decide +kernel
  have line : program.fetch (pos 419) = some ⟨1313,.nar (some 4075300)⟩ := by decide +kernel
  refine ⟨atPC cleared 420,.cons (u := atPC cleared 419) ?_ (.cons ?_ (.nil _)),rfl,?_⟩
  · simp only [transition,atPC,init,Option.bind_eq_bind,Option.bind]
    rfl
  · simp only [transition,atPC,line,Option.bind_eq_bind,Option.bind]
    rfl
  · simp [count,atPC,cleared,Store.read_write]

private theorem edge (s t : State) (i j : Nat) (op next : Op)
    (src : (i,op) ∈ rows) (dst : (j,next) ∈ rows) (a : Action)
    (run : execute program (atPC s i) (pos i) op a = some (atPC t j)) :
    Edge (atPC s i) (atPC t j) := by
  refine ⟨⟨_,_,src,rfl⟩,.act a ?_,⟨_,_,dst,rfl⟩⟩
  have h := fetch src
  cases f : program.fetch (pos i) with
  | none => simp [f] at h
  | some ins =>
    simp [f] at h
    rw [← h] at run
    change ((program.fetch (pos i)).bind fun ins =>
      execute program (atPC s i) (pos i) ins.op a) = _
    rw [f]
    exact run

private theorem advance (s t : State) (i j : Fin 9) (a : Action)
    (run : execute program (atPC s rows[i].1) (pos rows[i].1) rows[i].2 a =
      some (atPC t rows[j].1)) :
    Edge (atPC s rows[i].1) (atPC t rows[j].1) :=
  edge s t _ _ rows[i].2 rows[j].2 (List.getElem_mem _) (List.getElem_mem _) a run

/-- Choose the retry answer. Each edge is checked against the Steam VM. -/
theorem repeatable (s : State) (enabled : count s + 1 ≠ 3) :
    Loop Edge header (atPC s 420) (atPC (increased (selected s)) 420) := by
  let u := selected s
  let v := increased u
  have pick := advance s u 1 2 (.choose 1) rfl
  have skip := advance u u 2 3 .advance (by
    change execute program (atPC u 421) (pos 421) (.test (.bin .eq (.read answer) (.lit 0)) 437)
      .advance = some (atPC u 437)
    simp [execute,atPC,pos,u,selected,Expr.eval,Store.read_write,truth])
  have choose := advance u u 3 4 .advance (by
    change execute program (atPC u 437) (pos 437) (.test (.bin .eq (.read answer) (.lit 1)) 453)
      .advance = some (atPC u 438)
    simp [execute,atPC,pos,u,selected,Expr.eval,Store.read_write,truth])
  have inc := advance u v 6 7 .advance rfl
  have test := advance v v 7 8 .advance (by
    change execute program (atPC v 441) (pos 441) (.test (.bin .eq (.read counter) (.lit 3)) 452)
      .advance = some (atPC v 452)
    unfold count at enabled
    simp [execute,atPC,pos,v,increased,count,u,selected,Expr.eval,Store.read_write,truth,
      show counter ≠ answer by decide,enabled])
  exact ⟨rfl,_,.cons pick rfl (.cons skip rfl (.cons choose rfl
    (.cons (advance u u 4 5 .advance rfl) rfl (.cons (advance u u 5 6 .advance rfl) rfl
    (.cons inc rfl (.cons test rfl (.cons (advance v v 8 0 .advance rfl) rfl
    (.last (advance v v 0 1 .advance rfl) rfl))))))))⟩

/-- Above 3, every further increment stays above 3. The five classes
    0, 1, 2, 3, ≥4 preserve first-return behavior for nonnegative counters. -/
def bucket (s : State) : Int := min (count s) 4

theorem congruence (ht : header t = true) (eq : bucket s = bucket t)
    {u : State} (l : Loop Edge header s u) :
    ∃ v, Loop Edge header t v ∧ bucket u = bucket v := by
  obtain ⟨inc,neq,_⟩ := increment l
  unfold bucket at eq
  have enabled : count t + 1 ≠ 3 := by omega
  have h := repeatable t enabled
  have cur : atPC t 420 = t := by
    have c := eq_of_beq ht
    unfold atPC
    rw [← c]
  rw [cur] at h
  have := (increment h).1
  exact ⟨_,h,by unfold bucket; omega⟩

/-- The star on full states from a zero counter needs at most two factors.
    No counter quotient is used to identify endpoints. -/
theorem collapse (zero : count s = 0) :
    Star (Loop Edge header) s t ↔ s = t ∨ Loop Edge header s t ∨
      ∃ u, Loop Edge header s u ∧ Loop Edge header u t := by
  constructor
  · intro path
    cases path with
    | refl => exact .inl rfl
    | step a rest =>
      cases rest with
      | refl => exact .inr (.inl a)
      | step b rest =>
        cases rest with
        | refl => exact .inr (.inr ⟨_,a,b⟩)
        | step c _ =>
          have ha := increment a
          have hb := increment b
          have hc := increment c
          omega
  · rintro (rfl | a | ⟨u,a,b⟩)
    · exact .refl _
    · exact .step a (.refl _)
    · exact .step a (.step b (.refl _))

end Clannad.KleeneLoop.Scene1503
