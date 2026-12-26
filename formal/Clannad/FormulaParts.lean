import Clannad.FormulaTruth

namespace Clannad.Verify.FormulaTruth
open Guide

private def eqF (i : Nat) (v : Int := 1) : Expr := .bin .eq (.read ⟨.f,i⟩) (.lit v)
private def both := Expr.bin .and
private def posA : Cursor := ⟨423,226⟩
private def posF : Cursor := ⟨1430,539⟩
private def finish := Expr.bin .or (both (eqF 213) (eqF 214 0)) (both (eqF 214) (eqF 215 0))
private def pairA := both (eqF 405) (eqF 410 0)
private def pairB := both (eqF 129) (eqF 130 0)
private def pairC := both (eqF 500) (eqF 501 0)
private def april := both (both (both (both (both (both (eqF 300 0) (eqF 3)) pairA)
  pairB) pairC) (eqF 630 0)) finish
private def full := eqF 124 4
private def mastery := both (both (eqF 100 2) (eqF 101 2)) (both (eqF 103 2) (eqF 104 2))
private def counter := both (.bin .eq full mastery) (.bin .or full (.bin .eq (eqF 125) (.lit 0)))
private def gate := both (eqF 105 2) (.bin .gt (.read ⟨.f,124⟩) (.lit 0))

private def slice (p : Program) (g : Solver.Graph) (c : Catalog) (cards : List CardSite)
    (pc : Cursor) (x : ConditionFormula) (e : Expr)
    (scope : Option (Expr × Bool) := none) (keys : List Nat := []) :=
  component p g cards (query c x (paired pc e scope) keys)

variable {p : Program} {g : Solver.Graph} {c : Catalog} {cards : List CardSite}
  {s : State} {m : Choices} {es : FormulaEvents} {f : ConditionFormula} {z : CardSite} {b : Bool}

private theorem slice_ok {pc : Cursor} {e : Expr} {sc : Option (Expr × Bool)} {ks : List Nat}
    (ok : slice p g c cards pc f e sc ks = true)
    (run : Run p cards s m es) (pos : s.cursor = some pc)
    (scope : sc.all (fun t => (t.1.eval s.regs != 0) == t.2) = true := by rfl) :
    evalFormula es f = (e.eval s.regs != 0) :=
  component_sound ok run rfl pos scope

private theorem seven (h : FormulaEvents) (a b c d e f g : ConditionFormula) :
    evalFormula h (.all #[a,b,c,d,e,f,g]) =
    (evalFormula h a && evalFormula h b && evalFormula h c && evalFormula h d &&
      evalFormula h e && evalFormula h f && evalFormula h g) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalFormula,Array.all_eq_true']
  simp [Array.mem_push,forall_and,and_assoc]
private def aprilParts (p : Program) (g : Solver.Graph) (c : Catalog) (cards : List CardSite) :
    ConditionFormula → Bool
  | .all ⟨[a,b,d,e,f,h,i]⟩ =>
    let school := some (eqF 410,false)
    slice p g c cards posA a (eqF 300 0) school &&
    slice p g c cards posA b (eqF 630 0) school &&
    slice p g c cards posA d (eqF 3) school &&
    slice p g c cards posA e pairB (some (eqF 3,true)) &&
    slice p g c cards posA f pairC school &&
    slice p g c cards posA h pairA school [9] &&
    slice p g c cards posA i finish school
  | _ => false

private def skillParts (p : Program) (g : Solver.Graph) (c : Catalog) (cards : List CardSite) :
    ConditionFormula → Bool
  | .all ⟨[a,b,d,e,f,h,i]⟩ =>
    slice p g c cards posF a (eqF 100 2) none [9] &&
    slice p g c cards posF b (eqF 101 2) none [9,502] &&
    slice p g c cards posF d (eqF 103 2) none [9] &&
    slice p g c cards posF e (eqF 104 2) &&
    slice p g c cards posF f (eqF 105 2) &&
    slice p g c cards posF h (eqF 125) (some (full,true)) &&
    slice p g c cards posF i (.lit 1) &&
    slice p g c cards posF (.all #[]) counter
  | _ => false

private theorem and_eval (a b : Expr) (r : Store) :
    ((both a b).eval r != 0) = ((a.eval r != 0) && (b.eval r != 0)) := by
  simp [both,Expr.eval,truth]; split <;> simp_all

private theorem april_ok (ok : aprilParts p g c cards f = true)
    (run : Run p cards s m es) (pos : s.cursor = some posA)
    (sc : ((eqF 410).eval s.regs != 0) = false) :
    evalFormula es f = (april.eval s.regs != 0) := by
  unfold aprilParts at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,he⟩,hf⟩,hh⟩,hi⟩ := ok
  have hs : (some (eqF 410,false)).all (fun t => (t.1.eval s.regs != 0) == t.2) = true := by simp [sc]
  rw [seven,slice_ok ha run pos hs,slice_ok hb run pos hs,slice_ok hd run pos hs,
    slice_ok hf run pos hs,slice_ok hh run pos hs,slice_ok hi run pos hs]
  by_cases x : ((eqF 3).eval s.regs != 0) = true
  · rw [slice_ok he run pos (by simp [x])]
    simp only [april,and_eval,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  · simp [april,and_eval,x]

private theorem count_ok (r : Store) (h : (counter.eval r != 0) = true) :
    (full.eval r != 0) = (mastery.eval r != 0) ∧
    ((full.eval r != 0) = false → ((eqF 125).eval r != 0) = false) := by
  simp only [counter,and_eval,Bool.and_eq_true] at h
  constructor
  · have eq : full.eval r = mastery.eval r := by
      simpa [Expr.eval,truth] using h.1
    rw [eq]
  · intro no
    simpa [Expr.eval,truth,no] using h.2

private theorem skill_ok (ok : skillParts p g c cards f = true)
    (run : Run p cards s m es) (pos : s.cursor = some posF) :
    evalFormula es f = ((gate.eval s.regs != 0) && ((eqF 125).eval s.regs != 0)) := by
  unfold skillParts at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,he⟩,hf⟩,hh⟩,hi⟩,hc⟩ := ok
  have count := count_ok s.regs ((slice_ok hc run pos).symm.trans (by simp [evalFormula]))
  rw [seven,slice_ok ha run pos,slice_ok hb run pos,slice_ok hd run pos,slice_ok he run pos,
    slice_ok hf run pos,slice_ok hi run pos]
  simp only [mastery,and_eval,Bool.and_assoc] at count
  cases flag : (full.eval s.regs != 0) with
  | false =>
    have no := count.2 flag
    simp only [no,Bool.and_false]
    have bad := count.1.symm.trans flag
    simp only [← Bool.and_assoc] at bad ⊢
    simp [bad]
  | true =>
    rw [slice_ok hh run pos (by simp [flag])]
    have all := count.1.symm.trans flag
    have high : ((Expr.bin .gt (.read ⟨.f,124⟩) (.lit 0)).eval s.regs != 0) = true := by
      simp [full,eqF,Expr.eval,truth] at flag
      simp [Expr.eval,truth,flag]
    simp only [← Bool.and_assoc] at all ⊢
    simp [all,gate,and_eval,high,show (Expr.eval s.regs (.lit 1) != 0) = true by rfl]

/-- Split the conjunction at the VM guard, preserving conditional
dependencies. April's F129/F130 comparison only matters under F3.
The skill choice at 1009:0 only matters after four mastered skills. -/
def parts (p : Program) (g : Solver.Graph) (c : Catalog) (f : ConditionFormula)
    (arms : List (CardSite × Bool)) (skill : Bool) :=
  let xs := references c f
  let pc := if skill then posF else posA
  localOnly f && away xs pc &&
  (arms.all fun (z,b) => z.site.cursor == pc &&
    if skill then
      (z.site.branch == some (eqF 125,b) && z.site.scope == some (gate,true)) ||
      (!b && z.site.branch == some (gate,false))
    else z.site.branch == some (april,b) && z.site.scope == some (eqF 410,false)) &&
  (if skill then skillParts else aprilParts) p g c xs f

theorem parts_sound {arms : List (CardSite × Bool)} {skill : Bool}
    (ok : parts p g c f arms skill = true)
    (run : Run p (references c f) s m es) (arm : (z,b) ∈ arms)
    (hit : z.site.matches s .advance = true) :
    evalFormula {collect (earlier (references c f) z.site.order) s .advance m es with
      regs := s.regs.filter (·.1.bank == .g)} f = b := by
  simp only [parts,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨loc,off⟩,all⟩,chk⟩ := ok
  have info := all _ arm
  simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
  have pos := hit.1.1.1.1.trans (congrArg some (beq_iff_eq.mp info.1))
  rw [earlier_away off pos]
  refine Eq.trans (local_eval _ _ es ?_ loc) ?_
  · exact fun _ _ => ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  cases skill
  · have layout := info.2
    simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at layout
    have sc := hit.2
    have br := hit.1.2
    simp [layout.1,layout.2] at sc br
    rw [april_ok chk run pos (by simpa using sc)]
    simpa using br
  · rw [skill_ok chk run pos]
    have layout := info.2
    simp only [if_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at layout
    rcases layout with ⟨br,sc⟩ | ⟨rfl,br⟩
    · have x := hit.2
      have y := hit.1.2
      simp only [br,sc,Option.all_some,beq_iff_eq] at x y
      rw [x,y,Bool.true_and]
    · have y := hit.1.2
      simp only [br,Option.all_some,beq_iff_eq] at y
      rw [y,Bool.false_and]

end Clannad.Verify.FormulaTruth
