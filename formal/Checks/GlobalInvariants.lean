import Clannad.Endings
import Clannad.ComboRecords
import Clannad.GlobalInvariants
import Clannad.EntryBound

namespace Checks.GlobalInvariants

open Clannad Clannad.Generated Clannad.GlobalInvariants

-- Truncation, failed cancellation and a feasible relaxation must all fail.
#guard !Farkas.check Ending.monologueRows [1,1]
#guard !Farkas.check Ending.monologueRows [1,1,2]
#guard !Farkas.check (⟨[1,1],2⟩ :: Ending.monologueRows.tail) [1,1,1]

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"GlobalInvariants check failed: {msg}")

private def withExtraScene (p : Program) (sc : Scene) : Program :=
  { p with sceneTable := sc :: p.sceneList }

private def replaceScene (p : Program) (id : Nat) (sc : Scene) : Program :=
  { p with sceneTable := p.sceneList.map fun s => if s.id == id then sc else s }

private def syntheticScene (id : Nat) (ops : Array Op) : Scene :=
  Scene.mk id #[] (.flat (ops.map fun op => Instr.mk 1 op))

/-- Positive and negative regression tests for all 4 layers of `Clannad.GlobalInvariants`:
monotonicity, Steam achievements, Light Orb conservation, and ending/title-mode prerequisites. -/
def run : IO Unit := do
  let base := Generated.program
  -- 1. Positive checks on the real Steam build 6751983 program
  expect (checkMonotone base) "checkMonotone should accept Generated.program"
  expect (checkAchievements base) "checkAchievements should accept Generated.program"
  expect (checkLightOrbs base) "checkLightOrbs should accept Generated.program"
  expect (checkEndings base) "checkEndings should accept Generated.program"

  expect (ComboRecords.check base) "64HIT record policy rejected the generated program"
  for op in [Op.set ⟨.g,1010⟩ (.lit 0), .set ⟨.g,118⟩ (.lit 1), .dialog ⟨.g,23⟩,
      .jump 9071 100, .call 9071 84, .jump 2511 436] do
    let extra := withExtraScene base (syntheticScene 99001 #[op,.returnmenu])
    expect (!ComboRecords.check extra) s!"unchecked 64HIT writer or bypass {repr op}"
  for (id,pc,op) in [(9071,84,Op.go 92), (9071,88,.nar none), (9071,99,.go 100),
      (2511,253,.nar none), (2511,434,.call 9071 83), (2511,436,.set ⟨.g,23⟩ (.lit 0)),
      (417,237,.test (.read ⟨.g,45⟩) 257)] do
    let some sc := base.sceneList.find? (·.id == id) | throw (IO.userError s!"missing scene {id}")
    let changed := {sc with stream := Code.flat (sc.code.set! pc ⟨sc.code[pc]!.line,op⟩)}
    expect (!ComboRecords.check (replaceScene base id changed)) s!"accepted 64HIT mutation at {id}:{pc}"

  -- A call must not mint a second credit while the caller retains its own.
  let doubleCredit := replaceScene base 9999 (syntheticScene 9999 #[.call 6514 0])
  expect (!EntryBound.valid EntryBound.routes doubleCredit) "call into a paid region must fail"

  -- 2. Layer 1 (Monotonicity) negative regressions
  let resetClear := withExtraScene base (syntheticScene 99001 #[.set ⟨.g, 1⟩ (.lit 0), .returnmenu])
  expect (!checkMonotone resetClear) "checkMonotone must reject resetting clear flag G[1] := 0"

  let nonBinaryOrb := withExtraScene base (syntheticScene 99002 #[.set ⟨.g, 3⟩ (.lit 2), .returnmenu])
  expect (!checkMonotone nonBinaryOrb) "checkMonotone must reject non-binary G[3] := 2"

  let menuOverwrite := withExtraScene base (syntheticScene 99003 #[.menu ⟨.g, 1⟩ #[⟨1, none⟩], .returnmenu])
  expect (!checkMonotone menuOverwrite) "checkMonotone must reject menu write to monotone G[1]"

  let badMode := { base with mode := ⟨.g, 1⟩ }
  expect (!checkMonotone badMode) "checkMonotone must reject title mode targeting monotone G[1]"

  -- Scene 4800 nests an achievement award inside an outstanding orb gain.
  -- Keep the original guards and mutate one instruction at a time.
  let some source := base.sceneList.find? (·.id == 4800)
    | throw (IO.userError "Missing nested award scene")
  let rows := source.code
  let flat := { source with stream := Code.flat rows }
  expect (checkSceneAch flat && checkSceneOrb flat) "unmodified nested awards must pass"
  let mutate := fun (pc : Nat) (op : Op) =>
    { source with stream := Code.flat (rows.set! pc ⟨rows[pc]!.line, op⟩) }
  expect (!checkSceneAch (mutate 95 (.set ⟨.g,123⟩ (.bin .add (.read ⟨.g,123⟩) (.lit 2)))))
    "double achievement increment must fail"
  expect (!checkSceneOrb (mutate 90 (.go 98))) "jump past the orb guard and award must fail"
  expect (!checkSceneOrb (mutate 98 (.nar none))) "interrupt while an orb is pending must fail"

  -- Balance conservation alone cannot detect a lost achievement after the increment.
  expect (checkGrants base && checkSceneGrant flat) "the original grant paths must pass"
  let interrupt := mutate 99 (.nar (some 1))
  expect (checkSceneOrb interrupt && !checkSceneGrant interrupt)
    "an interrupt after the increment but before the grant must fail"
  expect (!checkSceneGrant (mutate 100 (.call 9079 14)))
    "a gain cannot dispatch to the spend entry"
  expect (!checkSceneGrant (syntheticScene 99011 #[.call 9079 0]))
    "a caller without an earned source cannot award the first Light Orb"
  let some grant := base.sceneList.find? (·.id == 9079)
    | throw (IO.userError "Missing Light Orb grant scene")
  let change := fun (pc : Nat) (op : Op) =>
    { grant with stream := Code.flat (grant.code.set! pc ⟨grant.code[pc]!.line,op⟩) }
  expect (!checkSceneGrant (change 2 (.go 3))) "skipping G[114] must fail"
  expect (!checkSceneGrant (change 6 (.test (.bin .eq (.read ⟨.g,0⟩) (.lit 14)) 12)))
    "an unreachable full-balance threshold must fail"
  expect (!checkSceneGrant (change 8 (.go 9))) "skipping G[115] must fail"

  -- 3. Layer 2 (Steam Achievements) negative regressions
  let jumpAchInterior := withExtraScene base (syntheticScene 99004 #[.jump 4800 94])
  expect (!checkAchievements jumpAchInterior) "checkAchievements must reject external jump into achievement interior 4800:94"

  let jumpAch9079 := withExtraScene base (syntheticScene 99004 #[.jump 9079 9])
  expect (!checkAchievements jumpAch9079) "checkAchievements must reject external jump into achievement interior 9079:9"

  let directPlat := withExtraScene base (syntheticScene 99005 #[.set ⟨.g, 102⟩ (.lit 1), .returnmenu])
  expect (!checkAchievements directPlat) "checkAchievements must reject unguarded G[102] := 1"

  let directCounter := withExtraScene base (syntheticScene 99006 #[.set ⟨.g, 123⟩ (.lit 21), .returnmenu])
  expect (!checkAchievements directCounter) "checkAchievements must reject unguarded G[123] write"

  -- 4. Layer 3 (Light Orbs) negative regressions
  let directOrbWrite := withExtraScene base (syntheticScene 99007 #[.set ⟨.g, 0⟩ (.lit 13), .returnmenu])
  expect (!checkLightOrbs directOrbWrite) "checkLightOrbs must reject unguarded G[0] := 13"

  let bypassSpendGuard := withExtraScene base (syntheticScene 99008 #[.jump 6429 149])
  expect (!checkLightOrbs bypassSpendGuard) "checkLightOrbs must reject jumping into Fuko spend window"

  let jumpOrbInterior := withExtraScene base (syntheticScene 99009 #[.jump 2511 740])
  expect (!checkLightOrbs jumpOrbInterior) "checkLightOrbs must reject jumping into Light Orb gain interior"

  let bypassWish10 := withExtraScene base (syntheticScene 99010 #[.jump 6802 2623])
  expect (!checkLightOrbs bypassWish10) "checkLightOrbs must reject jumping directly into wish-10 guarded window"

  let badSpendOp := replaceScene base 6429 (syntheticScene 6429 #[
    .set ⟨.g, 32⟩ (.lit 1),
    .set ⟨.g, 0⟩ (.bin .sub (.read ⟨.g, 0⟩) (.lit 2)),
    .returnmenu
  ])
  expect (!checkLightOrbs badSpendOp) "checkLightOrbs must reject corrupted spend block in scene 6429"

  -- 5. Layer 4 (Endings, All-Lights, True End, Title Mode) negative regressions
  let unguardedTrueEnd := withExtraScene base (syntheticScene 99011 #[.jump 6803 0])
  expect (!checkEndings unguardedTrueEnd) "checkEndings must reject unguarded jump to True End scene 6803"

  let unguardedGate6801 := withExtraScene base (syntheticScene 99012 #[.jump 6801 2105])
  expect (!checkEndings unguardedGate6801) "checkEndings must reject jumping directly to 6801:2105 gate"

  let directAllLights := withExtraScene base (syntheticScene 99013 #[.set ⟨.g, 115⟩ (.lit 1), .returnmenu])
  expect (!checkEndings directAllLights) "checkEndings must reject unguarded G[115] := 1"

  let directTrueEndFlag := withExtraScene base (syntheticScene 99014 #[.set ⟨.g, 45⟩ (.lit 1), .returnmenu])
  expect (!checkEndings directTrueEndFlag) "checkEndings must reject unguarded G[45] := 1"

  let directModeWrite := withExtraScene base (syntheticScene 99015 #[.set ⟨.g, 1007⟩ (.lit 3), .returnmenu])
  expect (!checkEndings directModeWrite) "checkEndings must reject direct write to title mode G[1007]"

  let forgedPromo3 := { base with promotions := base.promotions.push ⟨1, .lit 1, 3⟩ }
  expect (!checkEndings forgedPromo3) "checkEndings must reject unguarded promotion to title mode 3"

  let forgedPromo2 := { base with promotions := base.promotions.push ⟨1, .lit 1, 2⟩ }
  expect (!checkEndings forgedPromo2) "checkEndings must reject unguarded promotion to title mode 2"

  let forgedEntry6803 := { base with entries := base.entries.push ⟨1, 6803, .lit 1⟩ }
  expect (!checkEndings forgedEntry6803) "checkEndings must reject title entry directly into scene 6803"

end Checks.GlobalInvariants
