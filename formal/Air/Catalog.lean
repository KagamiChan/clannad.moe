import Steam.Coverage
import Steam.CatalogReduction
import Air.Verify

namespace Air
open Steam Steam.Reduction Clannad Lean

/-- Discharge bird obligations in the exact DREAM store that reached the save.
A skipped question and the second answer both select the zero-history root. -/
def guideHandoff (c : Catalog) (rows : Rows) (k : Slot) (no yes : Nat) (heard : Array Nat) : Post :=
  let left := c.prerequisite rows unrestricted "seen163" yes
  let right := c.prerequisite rows unrestricted "seen163" no
  fun i site => if site == "seen241+415282" then
      if heard.contains i then .fork 0 (some (.bin .eq (.read k) (.lit 1))) left.val (.lit false)
      else .fork 0 (some (.bin .eq (.read k) (.lit 1))) (.lit false) right.val
    else .lit true

theorem guideHandoff_sound {c rows k no yes s heard i}
    (pass : (guideHandoff c rows k no yes heard i "seen241+415282").eval s = true) :
    (heard.contains i = true ↔ s.read k = 1) ∧
    c.Covers rows unrestricted "seen163" (if s.read k = 1 then yes else no) s := by
  by_cases mem : i ∈ heard <;> by_cases h : s.read k = 1 <;>
    simp [guideHandoff, Formula.eval, Formula.combine, Expr.eval, truth, h,mem] at pass ⊢
  · exact (c.prerequisite rows unrestricted "seen163" yes).property s pass
  · exact (c.prerequisite rows unrestricted "seen163" no).property s pass

/-- Direct bird plans need a DREAM prefix that reaches the requested listening
history. A DREAM-only event cannot be earned by starting in the bird chapter. -/
def eventEligibility (c : Catalog) (rows : Rows) (roots bundle : Json) : Except String EventEligibility := do
  let bird ← c.chapterSites "seen163"
  let dream ← (← roots.getObjVal? "seen170/0").getNat?
  let no ← (← roots.getObjVal? "seen163/0").getNat?
  let yes ← (← roots.getObjVal? "seen163/1").getNat?
  let heard : Array Nat ← fromJson? (← bundle.getObjVal? "listened")
  return fun scene h root event =>
    let direct := scene == "seen163"
    if direct && !bird.contains (event.visit.getD event.trigger.1) then some false else
      event.reachable rows (if direct then dream else root) fun i => do
        guard ((← rows[i]?).site == "seen241+415282")
        let flag := heard.contains i
        guard (!direct || flag.toNat == h)
        return if flag then yes else no

/-- Ending plans start at the chapter root. Their replay includes an actual
DREAM run supplying the listening history before the first bird answer. -/
def goalPicks : GoalPicks := fun chapter entry h picks => do
  if chapter != "seen163/0" && chapter != "seen163/1" then
    return ← ordinaryPicks chapter entry h picks
  guard (entry == "seen170" && h == 0)
  let (dream,bird) := picks.span fun p => !p.1.startsWith "seen163+"
  guard (!bird.isEmpty && dream.contains ("seen190+183028",0) == (chapter == "seen163/1"))
  return bird

/-- A direct bird plan must state exactly the DREAM prerequisites that the
event uses, including a forbidden choice even if its menu was skipped. -/
def eventRoute (c : Catalog) : Except String RouteAdapter := do
  let bird ← c.chapterSites "seen163"
  return fun event plan route => do
    if route.entry != "seen163" then return ← ordinaryRoute event plan route
    let dream : List Required.Pick ← fromJson? (← plan.getObjVal? "dreamWitness")
    let required : List Required.Pick ← fromJson? (← plan.getObjVal? "requires")
    let excluded : Option Required.Pick ← fromJson? (plan.getObjValD "exclude")
    let prior := (event.prior ++ [event.trigger]).filter fun p => !bird.contains p.1
    unless !route.picks.isEmpty && route.picks.all (fun p => bird.contains p.1) &&
        !dream.any (fun p => bird.contains p.1) &&
        (dream.contains ("seen190+183028",0)).toNat == route.history &&
        required == prior && excluded == event.excluded.filter (fun p => !bird.contains p.1) do
      throw s!"Invalid DREAM history for {route.name}"
    return {route with entry := "seen170", history := 0, picks := dream ++ route.picks}

def verifyCatalog (c : Catalog) (bundle : Json) : Except String Unit := do
  for (id,card) in c.nodes do
    if let .menu _ _ points := card then
      unless points.all (· == 0) do throw s!"Unexpected AIR points at {id}"
  let (rows,roots) ← c.reductionInputs bundle entries []
  let some (.menu k ..) := c.nodes["seen190+183028"]? | throw "Missing DREAM listening choice"
  let no ← (← roots.getObjVal? "seen163/0").getNat?
  let yes ← (← roots.getObjVal? "seen163/1").getNat?
  let heard ← fromJson? (← bundle.getObjVal? "listened")
  let handoff := guideHandoff c rows k no yes heard
  for (scene,h) in entries do
    if scene == "seen163" then continue
    let root ← (← roots.getObjVal? s!"{scene}/{h}").getNat?
    let post := if scene == "seen170" then handoff else unrestricted
    unless c.checkReduction rows scene root [] post do
      throw s!"Catalog reduction failed at {scene}/{h}"

end Air
