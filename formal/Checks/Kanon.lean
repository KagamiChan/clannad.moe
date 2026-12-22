import Kanon.Verify
import Kanon.Evidence

open Steam Kanon

-- A call returns to the next retained instruction, skipping inert records.
private def first : Program := buildProgram #[
  ⟨⟨"event000", 4220⟩, .ret, 4226⟩,
  ⟨⟨"seen050", 10610⟩, .call ⟨"event000", 32⟩, 10634⟩,
  ⟨⟨"seen050", 14070⟩, .menu 6004 2, 14192⟩]

private def resumedAt : Option Loc := do
  let .next called ← step first (start false false) | none
  let .next resumed ← step first called | none
  return (← first resumed.pc).loc

#guard resumedAt == some ⟨"seen050", 14070⟩

#guard (first ⟨"event000", 4226⟩).isNone
#guard (step first { start false false with pc := ⟨"event000", 32⟩ }).isNone
private def pick (atMenu : Loc) (i : Nat) :=
  step first { start false false with pc := ⟨"seen050", 10634⟩ } (some ⟨atMenu, i⟩)

#guard (pick ⟨"seen050", 14070⟩ 1).isSome
#guard (pick ⟨"seen050", 14070⟩ 2).isNone
#guard (pick ⟨"seen050", 10634⟩ 1).isNone
#guard (decodeRow (Lean.Json.parse "[\"seen160\",177434,275,[6005,\"<=\",14,177466],177458]").toOption.get!).toOption ==
  some ⟨⟨"seen160", 177434⟩, .branch 6005 .le 14 ⟨"seen160", 177466⟩, 177458⟩
#guard (decodeRow (Lean.Json.parse "[\"seen160\",177434,275,[6005,\">\",14,177466],177458]").toOption.get!).toOption.isNone
#guard (decodeRow (Lean.Json.parse "[\"seen160\",177434,999,null,177458]").toOption.get!).toOption.isNone

#guard (restart ⟨⟨"seen401", 340446⟩, fun _ => 1, []⟩).regs 6005 == 0
#guard !checkEvidence first

-- Use the complete source to distinguish a changed guard from a missing row.
-- Parse the embedded JSON once and verify both the baseline and negative mutations.
private def checkSourceEvidence : Except String Unit := do
  let json ← Lean.Json.parse (include_str "../Steam/Kanon.json")
  let rawRows ← (← json.getObjVal? "program").getArr?
  let rows ← rawRows.mapM decodeRow
  unless checkEvidence (buildProgram rows) do
    throw "Kanon baseline evidence check failed"
  let mutations : List (String × Loc × Op) := [
    ("seen160+177434 (.branch 6005 .le 15)", ⟨"seen160", 177434⟩, .branch 6005 .le 15 ⟨"seen160", 177466⟩),
    ("seen166+86952 (.branch 12001 .eq 1)", ⟨"seen166", 86952⟩, .branch 12001 .eq 1 ⟨"seen166", 86984⟩),
    ("seen180+144314 (.set 44 0)", ⟨"seen180", 144314⟩, .set 44 0),
    ("seen180+184062 (.transfer \"seen410\")", ⟨"seen180", 184062⟩, .transfer "seen410")
  ]
  for (label, pc, op) in mutations do
    let mutated := rows.map fun row => if row.loc == pc then { row with op } else row
    if checkEvidence (buildProgram mutated) then
      throw s!"Kanon negative mutation check unexpectedly accepted: {label}"

#eval show IO Unit from IO.ofExcept checkSourceEvidence

-- An incorrect point gain can leave every subsequent menu and exit unchanged.
private def earned (a b : Int) :=
  (do
    let some p := compile #[
      ⟨⟨"seen050",10⟩,.menu 6004 2,20⟩, ⟨⟨"seen050",20⟩,.add 6005 1,30⟩,
      ⟨⟨"seen050",30⟩,.menu 6004 2,40⟩, ⟨⟨"seen050",40⟩,.add 6005 2,50⟩,
      ⟨⟨"seen050",50⟩,.exit,60⟩] | none
    let graph ← (Lean.Json.parse (r#"{"build":1,"entries":{"seen050":"seen050+10"},"nodes":{
      "seen050+10":{"score":[A,0],"options":["seen050+30","seen050+30"]},
      "seen050+30":{"score":[B,0],"options":["seen050+50","seen050+50"]},
      "seen050+50":{"marker":null}}}"#.replace "A" (toString a) |>.replace "B" (toString b))).toOption
    let c ← (Catalog.decode graph 1).toOption
    Kanon.verifyPath p c "seen050" 0 [⟨⟨"seen050",10⟩,0⟩,⟨⟨"seen050",30⟩,0⟩]
      ⟨"seen050",50⟩ : Option Steam.Trace).isSome

#guard earned 1 2
#guard !earned 2 1
#guard !earned 1 3

-- A clear adds its own bit and preserves the other bit on every return.
#guard (completion 2 "seen401+340446").eval (initial 3)
#guard !(completion 2 "seen401+340446").eval (initial 1)
#guard !(completion 0 "seen288+385918").eval (initial 0)
#guard !(completion 0 "other").eval (initial 2)

private def clearCheck (k : Nat) (h : Nat) :=
  (compile #[⟨⟨"seen401", 340340⟩, .set k 1, 340350⟩,
             ⟨⟨"seen401", 340446⟩, .exit, 340450⟩]).any fun p =>
    validate p Reduction.unrestricted #[0] #[⟨"seen401+340446", #[]⟩] "seen401" 0 0 h

#guard clearCheck 12001 2
#guard !clearCheck 12002 2
#guard !clearCheck 12002 1

-- The same exit needs two distinct score certificates after a merge.
private def scoreRows : Reduction.Rows :=
  #[⟨"s+10", #[1,2]⟩, ⟨"s+20", #[]⟩, ⟨"s+20", #[]⟩]

#guard scoreEdges scoreRows #[0,1,0] 0 #[1,0]
#guard !scoreEdges scoreRows #[0,1,0] 0 #[0,1]
#guard !scoreEdges scoreRows #[0,1] 0 #[1,0]
#guard !(scorePost scoreRows #[0,1,0] Reduction.unrestricted 1 "s+20").eval []
#guard (scorePost scoreRows #[0,1,0] Reduction.unrestricted 2 "s+20").eval []

-- Only the second answer receives a point. Both options end at the same site.
private def scoreCheck (totals : Array Int) :=
  (compile #[⟨⟨"s",10⟩,.menu 6004 2,11⟩,
             ⟨⟨"s",11⟩,.branch 6004 .eq 1 ⟨"s",20⟩,12⟩,
             ⟨⟨"s",12⟩,.add 6005 1,20⟩,
             ⟨⟨"s",20⟩,.exit,21⟩]).any fun p =>
    validate p Reduction.unrestricted totals scoreRows "s" 0 0 0

#guard scoreCheck #[0,0,1]
#guard !scoreCheck #[0,0,0]
#guard !scoreCheck #[0,1,0]
#guard !scoreCheck #[1,1,2]

-- A later award cannot compensate for a wrong total at the intervening menu.
private def intermediateScore (middle : Int) :=
  let rows : Reduction.Rows := #[⟨"s+10", #[1,1]⟩, ⟨"s+30", #[2,2]⟩, ⟨"s+50", #[]⟩]
  (compile #[⟨⟨"s",10⟩,.menu 6004 2,20⟩, ⟨⟨"s",20⟩,.add 6005 1,30⟩,
             ⟨⟨"s",30⟩,.menu 6004 2,40⟩, ⟨⟨"s",40⟩,.add 6005 2,50⟩,
             ⟨⟨"s",50⟩,.exit,60⟩]).any fun p =>
    validate p Reduction.unrestricted #[0,middle,3] rows "s" 0 0 0

#guard intermediateScore 1
#guard !intermediateScore 2
