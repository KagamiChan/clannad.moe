import Kanon.Semantics

/-! Kernel-checked local executions for build 25386434. Each entry pairs the
requested byte offset with the next retained row. The executable comparison
against the complete decoded model also checks gaps between retained records.
These are conditional traces, without a claim about title or save behavior. -/

namespace Kanon
open Steam

private abbrev Fragment := List (Nat × Row)

private def fetch (rows : Fragment) : Program := fun loc =>
  (rows.find? fun (raw, row) => raw == loc.pc && row.loc.scene == loc.scene).map Prod.snd

private def agrees (p : Program) (rows : Fragment) :=
  rows.all fun (raw, row) => p ⟨row.loc.scene, raw⟩ == some row

/-- Stop just before a specified guard or at an unanswered menu or exit. -/
private def observe (p : Program) (guards : List Nat) (s : State)
    (answers : List Answer) (fuel : Nat) : Option Loc := do
  let fuel + 1 := fuel | none
  let r ← p s.pc
  if answers.isEmpty && guards.contains r.loc.pc then return r.loc
  match r.op, answers with
  | .menu .., [] => return r.loc
  | .menu .., a :: rest =>
    let .next t ← step p s (some a) | none
    observe p guards t rest fuel
  | _, _ =>
    match ← step p s with
    | .next t => observe p guards t answers fuel
    | .exited t => guard answers.isEmpty; return t.pc
termination_by structural fuel

private def jan17 : Fragment := [
  (177354, ⟨⟨"seen160", 177354⟩, .set 38 1, 177364⟩),
  (177364, ⟨⟨"seen160", 177364⟩, .branch 11 .ne 1 ⟨"seen160", 177394⟩, 177386⟩),
  (177386, ⟨⟨"seen160", 177386⟩, .jump ⟨"seen160", 177404⟩, 177394⟩),
  (177394, ⟨⟨"seen160", 177394⟩, .set 38 0, 177404⟩),
  (177404, ⟨⟨"seen160", 177404⟩, .branch 27 .ne 1 ⟨"seen160", 177434⟩, 177426⟩),
  (177426, ⟨⟨"seen160", 177426⟩, .jump ⟨"seen160", 177476⟩, 177434⟩),
  (177434, ⟨⟨"seen160", 177434⟩, .branch 6005 .le 14 ⟨"seen160", 177466⟩, 177458⟩),
  (177458, ⟨⟨"seen160", 177458⟩, .jump ⟨"seen160", 177476⟩, 177466⟩),
  (177466, ⟨⟨"seen160", 177466⟩, .set 38 0, 177476⟩),
  (177476, ⟨⟨"seen160", 177476⟩, .branch 38 .ne 1 ⟨"seen160", 177506⟩, 177498⟩),
  (177498, ⟨⟨"seen160", 177498⟩, .jump ⟨"seen160", 177522⟩, 177506⟩),
  (177506, ⟨⟨"seen160", 177506⟩, .transfer "seen166", 177522⟩),
  (177522, ⟨⟨"seen160", 180666⟩, .branch 11 .ne 0 ⟨"seen160", 180696⟩, 180688⟩),
  (0, ⟨⟨"seen166", 37308⟩, .menu 6004 2, 37502⟩)]

private def weekend (score mai met : Int) :=
  observe (fetch jan17) [180666]
    ⟨⟨"seen160", 177354⟩, fun k =>
      if k = 6005 then score else if k = 11 then mai else if k = 27 then met else 0, []⟩ [] 12

theorem score15 :
    weekend 14 0 1 = some ⟨"seen166", 37308⟩ ∧
    weekend 15 0 1 = some ⟨"seen160", 180666⟩ ∧
    weekend 15 0 0 = some ⟨"seen166", 37308⟩ ∧
    weekend 14 1 1 = some ⟨"seen160", 180666⟩ := by decide

private def ayu : Fragment := [
  (183238, ⟨⟨"seen180", 183238⟩, .menu 6004 2, 183394⟩),
  (183394, ⟨⟨"seen180", 183394⟩, .branch 6004 .eq 0 ⟨"seen180", 183426⟩, 183418⟩),
  (183418, ⟨⟨"seen180", 183418⟩, .jump ⟨"seen180", 183458⟩, 183426⟩),
  (183458, ⟨⟨"seen180", 184000⟩, .branch 27 .ne 1 ⟨"seen180", 184030⟩, 184022⟩),
  (184022, ⟨⟨"seen180", 184022⟩, .jump ⟨"seen180", 185682⟩, 184030⟩),
  (184030, ⟨⟨"seen180", 184030⟩, .branch 6005 .le 18 ⟨"seen180", 184062⟩, 184054⟩),
  (184054, ⟨⟨"seen180", 184054⟩, .jump ⟨"seen180", 185682⟩, 184062⟩),
  (184062, ⟨⟨"seen180", 184062⟩, .branch 41 .ne 1 ⟨"seen180", 184092⟩, 184084⟩),
  (184084, ⟨⟨"seen180", 184084⟩, .jump ⟨"seen180", 185682⟩, 184092⟩),
  (184092, ⟨⟨"seen180", 185666⟩, .transfer "seen410", 185682⟩),
  (185682, ⟨⟨"seen180", 187066⟩, .jump ⟨"seen180", 190840⟩, 187076⟩),
  (190840, ⟨⟨"seen180", 229770⟩, .menu 6004 2, 229934⟩),
  (0, ⟨⟨"seen410", 16002⟩, .menu 6004 2, 16150⟩)]

private def ayuEntry (score met promised : Int) :=
  let menu : Loc := ⟨"seen180", 183238⟩
  observe (fetch ayu) [] ⟨menu, fun k =>
    if k = 6005 then score else if k = 27 then met else if k = 41 then promised else 0, []⟩
    [⟨menu, 0⟩] 10

theorem score19 :
    ayuEntry 18 1 1 = some ⟨"seen180", 229770⟩ ∧
    ayuEntry 19 1 1 = some ⟨"seen410", 16002⟩ ∧
    ayuEntry 19 0 1 = some ⟨"seen180", 229770⟩ ∧
    ayuEntry 19 1 0 = some ⟨"seen180", 229770⟩ := by decide

private def clearGates : Fragment := [
  (37308, ⟨⟨"seen166", 37308⟩, .menu 6004 2, 37502⟩),
  (37502, ⟨⟨"seen166", 37502⟩, .branch 6004 .eq 0 ⟨"seen166", 37534⟩, 37526⟩),
  (37526, ⟨⟨"seen166", 37526⟩, .jump ⟨"seen166", 37566⟩, 37534⟩),
  (37534, ⟨⟨"seen166", 37534⟩, .branch 6004 .eq 1 ⟨"seen166", 37566⟩, 37558⟩),
  (37558, ⟨⟨"seen166", 37558⟩, .jump ⟨"seen166", 39618⟩, 37566⟩),
  (37566, ⟨⟨"seen166", 39602⟩, .transfer "seen180", 39618⟩),
  (39618, ⟨⟨"seen166", 86952⟩, .branch 12001 .ne 1 ⟨"seen166", 86984⟩, 86976⟩),
  (86976, ⟨⟨"seen166", 86976⟩, .jump ⟨"seen166", 88436⟩, 86984⟩),
  (86984, ⟨⟨"seen166", 86984⟩, .menu 6004 2, 87146⟩),
  (88436, ⟨⟨"seen166", 94086⟩, .menu 6004 3, 94260⟩),
  (0, ⟨⟨"seen180", 16376⟩, .branch 11 .ne 0 ⟨"seen180", 16406⟩, 16398⟩),
  (105726, ⟨⟨"seen248", 105726⟩, .branch 12002 .ne 1 ⟨"seen248", 105758⟩, 105750⟩),
  (105750, ⟨⟨"seen248", 105750⟩, .jump ⟨"seen248", 107534⟩, 105758⟩),
  (105758, ⟨⟨"seen248", 107036⟩, .menu 6004 2, 107146⟩),
  (107534, ⟨⟨"seen248", 156452⟩, .branch 49 .ne 1 ⟨"seen248", 156482⟩, 156474⟩)]

private def makoto (nayuki mai : Bool) (index : Nat) :=
  let menu : Loc := ⟨"seen166", 37308⟩
  observe (fetch clearGates) [16376] { start nayuki mai with pc := menu } [⟨menu, index⟩] 9

private def maiGate (nayuki mai : Bool) :=
  observe (fetch clearGates) [156452]
    { start nayuki mai with pc := ⟨"seen248", 105726⟩ } [] 3

theorem clearHistories :
    makoto false false 1 = some ⟨"seen166", 94086⟩ ∧
    makoto false true 1 = some ⟨"seen166", 94086⟩ ∧
    makoto true false 1 = some ⟨"seen166", 86984⟩ ∧
    makoto true true 1 = some ⟨"seen166", 86984⟩ ∧
    makoto true true 0 = some ⟨"seen180", 16376⟩ ∧
    maiGate false false = some ⟨"seen248", 156452⟩ ∧
    maiGate true false = some ⟨"seen248", 156452⟩ ∧
    maiGate false true = some ⟨"seen248", 107036⟩ ∧
    maiGate true true = some ⟨"seen248", 107036⟩ := by decide

private def delayed : Fragment := [
  (141946, ⟨⟨"seen180", 141946⟩, .menu 6004 2, 142056⟩),
  (142056, ⟨⟨"seen180", 142056⟩, .branch 6004 .eq 0 ⟨"seen180", 142088⟩, 142080⟩),
  (142080, ⟨⟨"seen180", 142080⟩, .jump ⟨"seen180", 142120⟩, 142088⟩),
  (142088, ⟨⟨"seen180", 142088⟩, .branch 6004 .eq 1 ⟨"seen180", 142120⟩, 142112⟩),
  (142112, ⟨⟨"seen180", 142112⟩, .jump ⟨"seen180", 144334⟩, 142120⟩),
  (142120, ⟨⟨"seen180", 144314⟩, .set 44 1, 144324⟩),
  (144324, ⟨⟨"seen180", 144324⟩, .jump ⟨"seen180", 145144⟩, 144334⟩),
  (144334, ⟨⟨"seen180", 150326⟩, .menu 6004 2, 150448⟩),
  (145144, ⟨⟨"seen180", 150326⟩, .menu 6004 2, 150448⟩),
  (150448, ⟨⟨"seen180", 150448⟩, .branch 6004 .eq 0 ⟨"seen180", 150480⟩, 150472⟩),
  (150472, ⟨⟨"seen180", 150472⟩, .jump ⟨"seen180", 150512⟩, 150480⟩),
  (150480, ⟨⟨"seen180", 150480⟩, .branch 6004 .eq 1 ⟨"seen180", 150512⟩, 150504⟩),
  (150504, ⟨⟨"seen180", 150504⟩, .jump ⟨"seen180", 153666⟩, 150512⟩),
  (150512, ⟨⟨"seen180", 153656⟩, .jump ⟨"seen180", 156178⟩, 153666⟩),
  (153666, ⟨⟨"seen180", 156178⟩, .branch 44 .ne 1 ⟨"seen180", 156208⟩, 156200⟩),
  (156178, ⟨⟨"seen180", 156178⟩, .branch 44 .ne 1 ⟨"seen180", 156208⟩, 156200⟩),
  (156200, ⟨⟨"seen180", 156200⟩, .jump ⟨"seen180", 157686⟩, 156208⟩),
  (156208, ⟨⟨"seen180", 157686⟩, .branch 44 .ne 0 ⟨"seen180", 157716⟩, 157708⟩),
  (157686, ⟨⟨"seen180", 157686⟩, .branch 44 .ne 0 ⟨"seen180", 157716⟩, 157708⟩),
  (157708, ⟨⟨"seen180", 157708⟩, .jump ⟨"seen180", 163954⟩, 157716⟩),
  (157716, ⟨⟨"seen180", 163938⟩, .transfer "seen259", 163954⟩),
  (163954, ⟨⟨"seen180", 176414⟩, .branch 27 .ne 1 ⟨"seen180", 176444⟩, 176436⟩),
  (176436, ⟨⟨"seen180", 176436⟩, .jump ⟨"seen180", 189524⟩, 176444⟩),
  (176444, ⟨⟨"seen180", 183238⟩, .menu 6004 2, 183394⟩),
  (189524, ⟨⟨"seen180", 189524⟩, .branch 27 .ne 0 ⟨"seen180", 189554⟩, 189546⟩),
  (189554, ⟨⟨"seen180", 229770⟩, .menu 6004 2, 229934⟩)]

/-- The second answer overwrites register 6004. The earlier answer survives
in register 44 and still determines the branch at seen180+156178. Register
27 must also be set to reach the next Ayu menu. -/
private def afterSecond (met : Int) (first second : Nat) :=
  let menu : Loc := ⟨"seen180", 141946⟩
  observe (fetch delayed) [163938]
    ⟨menu, fun k => if k = 27 then met else 0, []⟩
    [⟨menu, first⟩, ⟨⟨"seen180", 150326⟩, second⟩] 20

theorem delayedChoice :
    afterSecond 0 0 0 = some ⟨"seen180", 229770⟩ ∧
    afterSecond 1 0 0 = some ⟨"seen180", 183238⟩ ∧
    afterSecond 1 0 1 = some ⟨"seen180", 183238⟩ ∧
    afterSecond 1 1 0 = some ⟨"seen180", 163938⟩ ∧
    afterSecond 1 1 1 = some ⟨"seen180", 163938⟩ := by decide

private def clearWrites : Fragment := [
  (385812, ⟨⟨"seen288", 385812⟩, .set 12002 1, 385822⟩),
  (385822, ⟨⟨"seen288", 385918⟩, .exit, 385926⟩),
  (340340, ⟨⟨"seen401", 340340⟩, .set 12001 1, 340350⟩),
  (340350, ⟨⟨"seen401", 340446⟩, .exit, 340454⟩)]

private def replayClears (pc : Loc) (nayuki mai : Bool) : Option (Int × Int) := do
  let p := fetch clearWrites
  let .next s ← step p { start nayuki mai with pc } | none
  let .exited t ← step p s | none
  let fresh := restart t
  return (fresh.regs 12001, fresh.regs 12002)

theorem clearPersistence :
    replayClears ⟨"seen401", 340340⟩ false false = some (1, 0) ∧
    replayClears ⟨"seen288", 385812⟩ false false = some (0, 1) ∧
    replayClears ⟨"seen401", 340340⟩ false true = some (1, 1) ∧
    replayClears ⟨"seen288", 385812⟩ true false = some (1, 1) := by decide


private def jan18 : Fragment := [
  (0, ⟨⟨"seen180", 16376⟩, .branch 11 .ne 0 ⟨"seen180", 16406⟩, 16398⟩),
  (16398, ⟨⟨"seen180", 16398⟩, .jump ⟨"seen180", 18186⟩, 16406⟩),
  (16406, ⟨⟨"seen180", 18186⟩, .branch 11 .ne 1 ⟨"seen180", 18216⟩, 18208⟩),
  (18186, ⟨⟨"seen180", 18186⟩, .branch 11 .ne 1 ⟨"seen180", 18216⟩, 18208⟩),
  (18208, ⟨⟨"seen180", 18208⟩, .jump ⟨"seen180", 55378⟩, 18216⟩),
  (18216, ⟨⟨"seen180", 38766⟩, .menu 6004 2, 38902⟩),
  (55378, ⟨⟨"seen180", 55378⟩, .branch 35 .ne 0 ⟨"seen180", 55408⟩, 55400⟩),
  (55400, ⟨⟨"seen180", 55400⟩, .jump ⟨"seen180", 63532⟩, 55408⟩),
  (55408, ⟨⟨"seen180", 63532⟩, .branch 35 .ne 1 ⟨"seen180", 63562⟩, 63554⟩),
  (63532, ⟨⟨"seen180", 63532⟩, .branch 35 .ne 1 ⟨"seen180", 63562⟩, 63554⟩),
  (63554, ⟨⟨"seen180", 63554⟩, .jump ⟨"seen180", 110472⟩, 63562⟩),
  (63562, ⟨⟨"seen180", 80504⟩, .menu 6004 2, 80710⟩),
  (110472, ⟨⟨"seen180", 110472⟩, .branch 11 .ne 0 ⟨"seen180", 110516⟩, 110494⟩),
  (110516, ⟨⟨"seen180", 110516⟩, .branch 11 .eq 0 ⟨"seen180", 110578⟩, 110538⟩),
  (110538, ⟨⟨"seen180", 110568⟩, .jump ⟨"seen180", 110578⟩, 110578⟩),
  (110578, ⟨⟨"seen180", 110578⟩, .branch 11 .ne 0 ⟨"seen180", 110640⟩, 110600⟩),
  (110640, ⟨⟨"seen180", 110640⟩, .branch 11 .ne 0 ⟨"seen180", 110670⟩, 110662⟩),
  (110670, ⟨⟨"seen180", 111688⟩, .branch 11 .ne 1 ⟨"seen180", 111718⟩, 111710⟩),
  (111710, ⟨⟨"seen180", 111710⟩, .jump ⟨"seen180", 134938⟩, 111718⟩),
  (134938, ⟨⟨"seen180", 135008⟩, .branch 6002 .le 2 ⟨"seen180", 135040⟩, 135032⟩),
  (135032, ⟨⟨"seen180", 135032⟩, .jump ⟨"seen180", 135074⟩, 135040⟩),
  (135074, ⟨⟨"seen180", 135074⟩, .branch 35 .ne 1 ⟨"seen180", 135104⟩, 135096⟩),
  (135096, ⟨⟨"seen180", 135096⟩, .jump ⟨"seen180", 135120⟩, 135104⟩),
  (135120, ⟨⟨"seen180", 135120⟩, .branch 11 .ne 1 ⟨"seen180", 135150⟩, 135142⟩),
  (135142, ⟨⟨"seen180", 135142⟩, .jump ⟨"seen180", 135166⟩, 135150⟩),
  (135166, ⟨⟨"seen180", 141946⟩, .menu 6004 2, 142056⟩)]

private def morning (mai shiori : Int) :=
  observe (fetch jan18) []
    ⟨⟨"seen180", 0⟩, fun k => if k = 11 then mai else if k = 35 then shiori else 0, []⟩ [] 24

theorem january18 :
    morning 1 0 = some ⟨"seen180", 38766⟩ ∧
    morning 0 1 = some ⟨"seen180", 80504⟩ ∧
    morning 0 0 = some ⟨"seen180", 141946⟩ := by decide

def checkEvidence (p : Program) : Bool :=
  [jan17, jan18, ayu, clearGates, delayed, clearWrites].all (agrees p)

end Kanon
