import Clannad.Generated.Program
import Clannad.Verify.Diagnose
import Checks.Parallel

namespace Clannad.Verify
open Generated Solver Lean

private def exampleJoin : HiddenJoin :=
  ⟨(424,249),(424,989)⟩

/-- A local comparison with only one arm compares that arm with itself. -/
private def localAgreementTest : IO Unit := do
  let arm : Arm := default
  match localAgreement program (default : Graph) {} exampleJoin #[arm] with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "single-arm localAgreement was accepted")
  match localAgreement program (default : Graph) {} exampleJoin #[arm,arm] with
  | .ok _ => pure ()
  | .error why => throw (IO.userError s!"equal two-arm localAgreement failed: {why}")

/-- A completed sibling cannot mask a cycle. The recursive case never
repeats a full VM state, and the menu case keeps consuming default inputs. -/
private def replayProgressTest : IO Unit := do
  let scene := 900000
  let make := fun code => Program.mk [Scene.mk scene #[] code] #[⟨1,scene,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let slot : Slot := ⟨.f,0⟩
  let menu := Op.menu slot #[⟨1,none⟩,⟨2,none⟩]
  let target := Planner.prepareCardSites #[{id := "exit", site := ⟨⟨scene,2⟩,none,none,none,0⟩}]
  let pt : Checkpoint := default
  for op in [Op.go 3, .call scene 3, .go 0] do
    let p := make (.flat #[⟨1,menu⟩,⟨2,.test (.read slot) 3⟩,⟨3,.returnmenu⟩,⟨4,op⟩])
    let some root := ({} : Path).step p (.enter 0) | throw (IO.userError "missing cycle fixture entry")
    if let .ok _ := walkArms p root .title then
      throw (IO.userError "hidden traversal accepted an unfinished sibling")
    let result := Planner.guidedTarget p {} {} {} #[] target none
    unless result.stop == .controlCycle && !Planner.isWitnessedLockout result do
      throw (IO.userError "cyclic defaults supplied a planner lockout")
    unless (Planner.guided p {} #[]).moves.isEmpty do
      throw (IO.userError "cyclic defaults supplied a guided prefix")
    let .unknown := Planner.runArm p {pt with path := root} (.choose 0) target none {}
      | throw (IO.userError "cyclic arm established a planner claim")
    if op == .go 0 then
      let tape : InputTape := ({} : InputTape).insert ⟨scene,0⟩ #[.choose 0,.choose 1]
      let .hit _ := Planner.runArm p {pt with path := root} (.choose 0) target none tape
        | throw (IO.userError "consuming the next recorded choice did not allow a revisit")
  let recursive := make (.flat #[⟨1,.call scene 2⟩,⟨2,.call scene 0⟩,
    ⟨3,.dialog slot⟩,⟨4,.ret⟩])
  unless (Planner.guided recursive {} #[]).moves.isEmpty do
    throw (IO.userError "a returning dialog helper hid recursive stack growth")
  -- A foreign, acyclic packed segment can exceed both the certificate
  -- rank and the former global traversal limit.
  let n := 500001
  let p := make (.branch n (.narration n 0 0) (.flat #[⟨1,.returnmenu⟩]))
  let some start := ({} : Path).step p (.enter 0) | throw (IO.userError "missing long fixture entry")
  let #[arm] ← IO.ofExcept (walkArms p start .title) | throw (IO.userError "lost long arm")
  unless arm.path.moves == [(.advance,n+1),(.enter 0,1)] do
    throw (IO.userError "truncated a terminating packed arm")

/-- A zero-option menu is an error, not a branch that silently disappears. -/
private def hiddenArmsTest : IO Unit := do
  let scene := Scene.mk 1 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨2,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 0)) 3⟩,
    ⟨3,.returnmenu⟩,
    ⟨4,.menu ⟨.f,1⟩ #[]⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let some root := ({state := {}} : Path).step p (.enter 0)
    | throw (IO.userError "hidden arm fixture lost its title entry")
  match walkArms p root .title with
  | .error _ => pure ()
  | .ok arms => throw (IO.userError s!"zero-option menu dropped into {arms.size} arm(s)")
  -- Gamebook and partner arm groups must contain exactly the pair {0,1}.
  let retry ← IO.ofExcept (atLine program 555 20)
  let caller : Cursor := ⟨1,0⟩
  let bookRoot : Path := {state := {stack := [caller]}}
  let bookArm (stack : List Cursor) (option : Nat) : Arm :=
    ⟨{state := {cursor := some (if option == 0 then retry else caller),stack}},
      [(if option == 0 then retry else caller,option)],none⟩
  let bookPair : ArmReplay := fun _ _ _ => .ok #[bookArm [caller] 0,bookArm [] 1]
  discard <| IO.ofExcept (bookArmsAt program bookRoot bookPair)
  let bookDuplicate : ArmReplay := fun _ _ _ => .ok #[bookArm [caller] 0,bookArm [caller] 0]
  match bookArmsAt program bookRoot bookDuplicate with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "duplicate gamebook arms were accepted")
  let menu : GameMenu := ⟨⟨0,0⟩,0,#[]⟩
  let variant : Guide.Variant := {id := "audit", partnerNodeId := "partner", active := true, choices := #[]}
  let partnerArm (option : Nat) (route : Cursor) : Arm :=
    ⟨{state := {cursor := some route}},[(menu.cursor,option)],none⟩
  let partnerPair : ArmReplay := fun _ _ _ =>
    .ok #[partnerArm 0 ⟨6445,0⟩,partnerArm 1 ⟨6501,0⟩]
  discard <| IO.ofExcept (partnerArmsAt program menu variant {} partnerPair)
  let partnerDuplicate : ArmReplay := fun _ _ _ =>
    .ok #[partnerArm 1 ⟨6501,0⟩,partnerArm 1 ⟨6501,0⟩]
  match partnerArmsAt program menu variant {} partnerDuplicate with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "duplicate partner arms were accepted")
  let partnerOutOfRange : ArmReplay := fun _ _ _ =>
    .ok #[partnerArm 0 ⟨6445,0⟩,partnerArm 2 ⟨6501,0⟩]
  match partnerArmsAt program menu variant {} partnerOutOfRange with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "an out-of-range partner arm was accepted")

private def indexOne (p : Program) (trace : Trace) : IO Corpus :=
  IO.ofExcept (({} : Corpus).indexTrace p {} trace)

/-- The menu row must replay the recorded execution. A forged index or a
checkpoint at the menu without that option is not evidence, and read mode has
the same coverage as the live corpus. -/
private def menuEvidenceTest : IO Unit := do
  let scene := Scene.mk 1 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨2,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let menu : GameMenu := ⟨⟨1,0⟩,1,#[⟨1,some 1⟩,⟨2,some 2⟩]⟩
  let trace : Trace := ⟨.steamDefault,#[(.enter 0,1),(.choose 0,1),(.advance,1)]⟩
  let db ← indexOne p trace
  let live := menuFindings p #[menu] db
  let liveOne := live.find? (·.id == "0001:1/1")
  let liveZero := live.find? (·.id == "0001:1/0")
  unless liveZero.any (·.status == "PASS") && liveOne.any (·.status == "EVIDENCE_GAP") do
    throw (IO.userError "read-mode menu coverage changed an unexecuted option")
  -- A stored occurrence whose recorded action is a different option is forged.
  let chooseZero := db.choiceHits[(menu.cursor,0)]!
  let forged := {db with choiceHits := db.choiceHits.insert (menu.cursor,1) chooseZero}
  let forgedRows := menuFindings p #[menu] forged
  unless forgedRows.find? (·.id == "0001:1/1") |>.any (·.status == "EVIDENCE_GAP") do
    throw (IO.userError "a forged menu hit was accepted")
  -- A hit that points at a nonexistent trace cannot become PASS.
  let dangling : Hit := ⟨0,1,99⟩
  let danglingDb := {db with choiceHits := ({} : Std.HashMap (Cursor × Nat) Hit).insert (menu.cursor,1) dangling}
  unless (menuFindings p #[menu] danglingDb).find? (·.id == "0001:1/1")
      |>.any (·.status == "EVIDENCE_GAP") do
    throw (IO.userError "a dangling menu trace was accepted")
  -- Live corpus and the raw-cache round trip must agree.
  IO.FS.withTempDir fun dir => do
    let file := dir / "menu.json"
    writeTapes db.traces file
    let read ← Corpus.read p {} file
    let readRows := menuFindings p #[menu] read
    let key := fun (f : Finding) => (f.kind,f.id,f.status)
    unless live.toList.map key == readRows.toList.map key do
      throw (IO.userError "live and raw-cache menu rows disagree")

/-- A retry that later chooses the exit is not the original option's exit. -/
private def menuRetryThenExitTest : IO Unit := do
  let caller := Scene.mk 1 #[] (.flat #[⟨1,.call 2 0⟩,⟨2,.returnmenu⟩])
  let menu := Scene.mk 2 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨2,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 0)) 3⟩,
    ⟨3,.ret⟩,
    ⟨4,.go 0⟩])
  let p := Program.mk [caller,menu] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let trace : Trace := ⟨.steamDefault,#[
    (.enter 0,1),(.advance,1),(.choose 1,1),(.advance,1),(.advance,1),
    (.choose 0,1),(.advance,1),(.advance,1)]⟩
  let db ← indexOne p trace
  let menuCursor : Cursor := ⟨2,0⟩
  unless (menuExitWitness? p db menuCursor 0).isSome do
    throw (IO.userError "the direct menu exit was rejected")
  if (menuExitWitness? p db menuCursor 1).isSome then
    throw (IO.userError "a retry followed by a later exit was accepted")

private def updateMenu (table : Guide.Menus) (scriptMenuId : String)
    (f : Guide.Menu → Array Guide.Menu) : Guide.Menus :=
  {table with bindings := table.bindings.flatMap fun m =>
    if m.scriptMenuId == scriptMenuId then f m else #[m]}

private def mutateOutcome (table : Guide.Menus)
    (scriptMenuId : String) (change : Guide.Outcome → Option Guide.Outcome) : Guide.Menus :=
  updateMenu table scriptMenuId fun m =>
    #[{m with choices := m.choices.map fun c =>
        if c.index != 4 then c else {c with outcome := c.outcome.bind change}}]

private def renameMenu (table : Guide.Menus) (scriptMenuId : String) :
    Guide.Menus :=
  updateMenu table scriptMenuId fun m =>
    #[{m with scriptMenuId := scriptMenuId ++ "-renamed"}]

private def removeMenu (table : Guide.Menus) (scriptMenuId : String) :
    Guide.Menus :=
  updateMenu table scriptMenuId fun _ => #[]

private def continueOutcome (f : Finding) :=
  f.kind == "menuOutcome" && f.id == "1006:52/04013310"

private def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- Locale evidence survives deletion or renaming of its physical declaration. -/
private def menuDeclarationTest (sections : Array Guide.Section) (physical : Guide.Menus) : IO Unit := do
  let (table,locale) ← loadMenuOutcomes "../data/locales" sections physical
  let languages ← loadLocaleLanguages "../data/locales"
  let rows := menuOutcomeFindings program table {} locale languages
  -- The original physical inventory had three five-option menus. Nagisa
  -- contributes a separate retry that was previously expressed as an aside.
  let expectedRetries := #[
    ("1006:52", #["17001020","17001030","17001040","17001050"]),
    ("1008:21", #["17001020","17001030","17001040","17001050"]),
    ("1009:54", #["17001020","17001040","17001050"]),
    ("6428:769", #["18071070"])]
  let retryIds := expectedRetries.flatMap fun (menu,serials) => serials.map fun serial => s!"{menu}/{serial}"
  let physicalRows := menuOutcomeFindings program physical {} (← loadLocaleOutcomes "../data/locales") languages
  let covered := fun (results : Array Finding) =>
    results.size == 16 && physicalRows.size == 4 &&
    physicalRows.all (fun row => !retryIds.contains row.id) &&
    retryIds.all (fun id => results.any (·.id == id)) &&
    (Std.HashSet.ofList (results.toList.map (·.id))).size == 16
  unless covered rows do
    throw (IO.userError "expected four physical outcomes, eleven migrated retries and the Nagisa retry")
  let mutateRetry := fun (change : Guide.Jump → Guide.Jump) =>
    sections.map fun ch => {ch with nodes := ch.nodes.map fun n =>
      if n.id != "fuuko_0210" then n else {n with jumps := n.jumps.map change}}
  let removed := sections.map fun ch => {ch with nodes := ch.nodes.map fun n =>
    if n.id != "fuuko_0210" then n else {n with jumps := #[]}}
  let (deleted,deletedLocale) ← loadMenuOutcomes "../data/locales" removed physical
  if covered (menuOutcomeFindings program deleted {} deletedLocale languages) then
    throw (IO.userError "deleting a canonical retry was accepted")
  let wrongTarget := mutateRetry fun j => {j with target := {j.target with nodeId := "fuuko_0490"}}
  if (← (loadMenuOutcomes "../data/locales" wrongTarget physical).toBaseIO).isOk then
    throw (IO.userError "a retry targeting a different menu was accepted")
  -- Without a corpus every valid declaration must still lack a witness.
  unless rows.all (fun r => r.status == "EVIDENCE_GAP") do
    throw (IO.userError "expected only missing witnesses for the reviewed menu declarations")
  let expectDirect (name expected : String) (changed : Guide.Menus) :
      IO Unit := do
    match (menuOutcomeFindings program changed {} locale languages).find? continueOutcome with
    | some row => unless row.status == expected do
        throw (IO.userError s!"{name}: expected {expected}, got {row.status}")
    | none => throw (IO.userError s!"{name} erased the finding")
  let retryOutcome := mutateOutcome table "1006:52" fun o => some {o with kind := "retry"}
  let deletedOutcome := mutateOutcome table "1006:52" fun _ => none
  let noText := mutateOutcome table "1006:52" fun o => some {o with textId := none}
  expectDirect "valid declaration without a corpus" "EVIDENCE_GAP" table
  expectDirect "changing the continue outcome to retry" "ERROR" retryOutcome
  expectDirect "deleting the continue outcome" "ERROR" deletedOutcome
  expectDirect "deleting the textId binding" "ERROR" noText
  expectDirect "renaming the continue menu" "ERROR" (renameMenu table "1006:52")
  expectDirect "removing the continue menu" "ERROR" (removeMenu table "1006:52")
  let blankEn := locale.map fun row =>
    if row.scriptMenuId == "1006:52" && row.lang == "en" && row.serial == "04013310" then
      {row with rendered := "   "} else row
  match (menuOutcomeFindings program table {} blankEn languages).find? continueOutcome with
  | some row => unless row.status == "ERROR" do
      throw (IO.userError "a blank English outcome text was accepted")
  | none => throw (IO.userError "a blank locale text erased the finding")
  let removeEn := locale.filter fun row =>
    !(row.scriptMenuId == "1006:52" && row.lang == "en" && row.serial == "04013310")
  match (menuOutcomeFindings program table {} removeEn languages).find? continueOutcome with
  | some row => unless row.status == "ERROR" do
      throw (IO.userError "a deleted English locale key was accepted")
  | none => throw (IO.userError "a deleted locale key erased the finding")
  let noEnglishOutcomeKeys := locale.filter (·.lang != "en")
  match (menuOutcomeFindings program table {} noEnglishOutcomeKeys languages).find? continueOutcome with
  | some row => unless row.status == "ERROR" do
      throw (IO.userError "removing the whole English outcome inventory was accepted")
  | none => throw (IO.userError "removing the whole English outcome inventory erased the finding")
  let withRendered := fun (lang text : String) =>
    locale.map fun row =>
      if row.scriptMenuId == "1006:52" && row.lang == lang && row.serial == "04013310" then
        {row with rendered := text} else row
  let expectLocaleError := fun (name lang text : String) => do
    match (menuOutcomeFindings program table {} (withRendered lang text) languages).find? continueOutcome with
    | some row => unless row.status == "ERROR" do
        throw (IO.userError s!"{name}: expected ERROR, got {row.status}")
    | none => throw (IO.userError s!"{name} erased the finding")
  expectLocaleError "English exit text replaced by legitimate retry text"
    "en" "Fails; returns to this menu"
  expectLocaleError "Japanese exit text replaced by legitimate retry text"
    "ja" "失敗。このメニューに戻る"
  expectLocaleError "Chinese exit text replaced by legitimate retry text"
    "zh" "失败，返回本菜单"
  expectLocaleError "English exit text replaced by unrecognized prose"
    "en" "Leaves the menu sometimes"
  let diagnostic := fun dir =>
    (·.bind (·.find? continueOutcome)) <$> diagnoseMenuRows program sections physical #[] {} "menuOutcome" dir
  unless (← diagnostic "../data/locales").any (·.status == "EVIDENCE_GAP") do
    throw (IO.userError "diagnose lost the localized outcome without a witness")
  IO.FS.withTempDir fun dir => do
    for lang in languages do
      IO.FS.createDirAll (dir / lang)
      IO.FS.writeFile (dir / lang / "core.json") (← IO.FS.readFile ("../data/locales" / lang / "core.json"))
      let source ← IO.FS.readFile ("../data/locales" / lang / "menus.json")
      let changed ← if lang != "en" then pure source else do
        let doc ← IO.ofExcept (Json.parse source)
        let values ← IO.ofExcept (doc.getObjVal? "values")
        let key := "menu.1006:52.choice.04013310.outcome"
        let before ← IO.ofExcept (values.getObjValAs? String key)
        unless before == "Leaves the menu (quit)" do
          throw (IO.userError "diagnose mutation requires the reviewed exit phrase")
        let changed := values.setObjVal! key (.str "Fails; returns to this menu")
        pure ((doc.setObjVal! "values" changed).compress)
      IO.FS.writeFile (dir / lang / "menus.json") changed
    unless (← diagnostic dir).any (fun row =>
        row.status == "ERROR" && has row.message "rendered outcome text in en") do
      throw (IO.userError "diagnose accepted the locale-only exit-to-retry mutation")
  let inverted := locale.map fun row =>
    if row.scriptMenuId == "1006:52" && row.serial == "17001020" && row.lang == "en" then
      {row with rendered := "Leaves the menu after {minimum} successes."}
    else row
  unless (menuOutcomeFindings program table {} inverted languages).any
      (fun r => r.id == "1006:52/17001020" && r.status == "ERROR") do
    throw (IO.userError "an inverted retry template with the correct placeholder passed")
  let expectSwap := fun (name menu left right : String) (langs : Array String) => do
    let swapped := locale.map fun row =>
      if row.scriptMenuId == menu && langs.contains row.lang && [left,right].contains row.serial then
        let other := if row.serial == left then right else left
        let peer := locale.find? fun r => r.scriptMenuId == menu && r.lang == row.lang && r.serial == other
        {row with rendered := peer.get!.rendered}
      else row
    let results := menuOutcomeFindings program table {} swapped languages
    for serial in [left,right] do
      let id := s!"{menu}/{serial}"
      unless results.any (fun r => r.id == id && r.status == "ERROR") do
        throw (IO.userError s!"{name}: {id} did not reject the swapped phrase")
  -- Options with identical transitions now share one template. Swap each
  -- trigger with a different one so both sides still have to fail.
  expectSwap "English conditional" "1006:52" "17001020" "17001040" #["en"]
  expectSwap "trilingual conditional" "1006:52" "17001030" "17001050" languages
  expectSwap "after-scene/level" "1008:21" "17001030" "17001020" #["en"]
  expectSwap "failure/level" "1008:21" "17001040" "17001050" languages
  expectSwap "bread/advance" "1009:54" "17001030" "04016300" #["en"]

private def menuOutcomeTest (sections : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) : IO Unit := do
  let opts : VerifyOptions := {only := some .menus}
  let retryOutcome := mutateOutcome table "1006:52" fun o => some {o with kind := "retry"}
  let deletedOutcome := mutateOutcome table "1006:52" fun _ => none
  let status := fun (r : Report) => (r.results.find? continueOutcome).map (·.status)
  let menuCursor ← IO.ofExcept (atLine program 1006 52)
  let some witness := (optionContinuations db menuCursor 4)[0]?.bind (fun o => db.traces[o.trace]?)
    | throw (IO.userError "the shared corpus has no recorded continue exit trace")
  let expectReportError (name : String) (changed : Guide.Menus) : IO Unit := do
    let report ← verifyBookWithCorpus program sections changed opts db
    unless report.results.any (fun f => f.status == "ERROR" &&
        (continueOutcome f || (f.id == "source-inventory" && has f.message "1006:52"))) do
      throw (IO.userError s!"{name} was accepted")
  let live ← verifyBookWithCorpus program sections table opts db
  for row in live.results do
    if row.kind == "menuOutcome" && row.status != "PASS" then
      throw (IO.userError s!"{row.status} {row.id}: {row.message}")
  unless status live == some "PASS" do
    throw (IO.userError "the continue option has no recorded exit witness")
  IO.FS.withTempDir fun dir => do
    let file := dir / "corpus.json"
    writeTapes #[witness] file
    let saved ← verifyBook program sections table {opts with corpus := some file}
    unless status saved == some "PASS" do
      throw (IO.userError "the saved-corpus replay lost the continue exit")
  let retry ← verifyBookWithCorpus program sections retryOutcome opts db
  match retry.results.find? continueOutcome with
  | some row => unless row.status == "ERROR" do
      throw (IO.userError "changing the continue outcome to retry was accepted")
  | none => throw (IO.userError "changing the continue outcome erased the finding")
  expectReportError "deleting the continue outcome" deletedOutcome
  expectReportError "renaming the continue menu" (renameMenu table "1006:52")
  expectReportError "removing the continue menu" (removeMenu table "1006:52")

private def auditMenus : Guide.Menus :=
  let out := fun kind => some ⟨kind,some "audit.outcome"⟩
  let menu : Guide.Menu :=
    { scriptMenuId := "0002:1", parentId := "pmenu",
      scene := "seen0002.ss", menuLine := 1, role := "live-choice",
      choices := #[
        ⟨some "opt0",some "1",0,none,false,out "retry"⟩,
        ⟨some "opt1",some "2",1,none,false,out "exit"⟩] }
  {bindings := #[menu]}

/-- Both legal approaches cross scenes. The primary also returns through a
callee. Removing the other source must fail even with no replay witnesses. -/
private def reversePromptTest : IO Unit := do
  let slot : Slot := ⟨.f,7⟩
  let choose := Op.menu slot #[⟨2,some 1⟩,⟨3,some 2⟩]
  let caller := Scene.mk 1 #[] (.flat #[
    ⟨1,choose⟩,⟨4,.test (.read slot) 5⟩,
    ⟨5,.nar (some 10)⟩,⟨6,.call 3 0⟩,⟨7,.jump 2 0⟩,
    ⟨8,.nar (some 20)⟩,⟨9,.jump 2 0⟩])
  let goal := Scene.mk 2 #[] (.flat #[⟨1,choose⟩,⟨4,.returnmenu⟩])
  let callee := Scene.mk 3 #[] (.flat #[⟨1,.ret⟩])
  let p := Program.mk [caller,goal,callee] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let alt : Guide.AlternatePrompt :=
    {availability := .all #[], promptSource := {scene := "seen0001.ss",line := 8,serial := "20"}}
  let m := {auditMenus.bindings[0]! with
    promptSource := some {scene := "seen0001.ss",line := 5,serial := "10"}}
  let both := {m with alternatePrompts := some #[alt]}
  let oneArm := {m with scope := some {scene := "seen0001.ss",line := 4,taken := true}}
  let check := fun vm binding => (promptFindings vm {bindings := #[binding]} {}).map (·.status)
  unless check p both == #["EVIDENCE_GAP"] && check p oneArm == #["EVIDENCE_GAP"] do
    throw (IO.userError "valid alternate union or scoped prompt rejected")
  unless check p m == #["ERROR"] do
    throw (IO.userError "missing alternate source passed reverse verification")
  let bypass := Scene.mk 4 #[] (.flat #[⟨1,.nar (some 30)⟩,⟨2,.jump 2 0⟩])
  let changed := {p with sceneTable := bypass :: p.sceneList, entries := p.entries.push ⟨2,4,.lit 1⟩}
  unless check changed both == #["ERROR"] do
    throw (IO.userError "incoming jump with unrelated numbered narration passed")

private def auditMenuProgram : Program :=
  let caller := Scene.mk 1 #[] (.flat #[⟨1,.call 2 0⟩,⟨2,.returnmenu⟩])
  let menu := Scene.mk 2 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨2,some 1⟩,⟨3,some 2⟩]⟩,
    ⟨4,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 0)) 4⟩,
    ⟨5,.go 0⟩,
    ⟨6,.ret⟩,
    ⟨7,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 1)) 6⟩,
    ⟨8,.ret⟩,
    ⟨9,.ret⟩])
  Program.mk [caller,menu] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]

private def auditMenuSection (retry : Bool) : Array Guide.Section :=
  let target := if retry then [⟨.retry,{sectionId := "audit",nodeId := "pmenu"},some true⟩] else []
  let node0 : Guide.Node := {(default : Guide.Node) with
    id := "opt0", kind := "option", jumps := target.toArray}
  let node1 : Guide.Node := {(default : Guide.Node) with
    id := "opt1", kind := "option"}
  let parent : Guide.Node := {(default : Guide.Node) with
    id := "pmenu", kind := "selection"}
  #[{(default : Guide.Section) with sectionId := "audit", nodes := #[parent,node0,node1]}]

private def menuLoopTest : IO Unit := do
  let p := auditMenuProgram
  let table := {auditMenus with bindings := auditMenus.bindings.map fun m =>
      {m with choices := m.choices.map fun c => {c with outcome := none}}}
  let trace : Trace := ⟨.steamDefault,#[(.enter 0,1),(.advance,1),(.choose 0,1),
    (.advance,1),(.advance,1)]⟩
  let db ← indexOne p trace
  let some good ← diagnoseMenuRows p (auditMenuSection true) table #[] db "menuLoop"
    | throw (IO.userError "diagnose lost the menu-loop report kind")
  unless good.any (fun f => f.id == "0002:1" && f.status == "PASS") do
    throw (IO.userError "a recorded first-decision retry with a chapter retry edge was rejected")
  let noEdge := menuLoopFindings p {} (auditMenuSection false) table db
  unless noEdge.any (fun f => f.id == "0002:1" && f.status == "ERROR") do
    throw (IO.userError "a recorded retry without a chapter retry edge was accepted")
  let mistarget : Array Guide.Section :=
    let bad := auditMenuSection true
    bad.map fun ch => {ch with nodes := ch.nodes.map fun n =>
      if n.id != "opt0" then n else
        {n with jumps := #[⟨.retry,{sectionId := "audit",nodeId := "opt1"},some true⟩]}}
  unless (menuLoopFindings p {} mistarget table db).any
      (fun f => f.id == "0002:1" && f.status == "ERROR") do
    throw (IO.userError "a retry edge pointing at another option covered the loop")

/-- #141: a truncated first occurrence must not hide a complete later trace,
in either corpus order; a later choice after a retry is not that retry's outcome. -/
private def auditCrossCallProgram : Program :=
  let caller := Scene.mk 1 #[] (.flat #[⟨1,.call 2 0⟩,⟨2,.returnmenu⟩])
  let menu := Scene.mk 2 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨2,some 1⟩,⟨3,some 2⟩]⟩,
    ⟨4,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 0)) 4⟩,
    ⟨5,.call 3 0⟩,
    ⟨6,.go 0⟩,
    ⟨7,.test (.bin .eq (.read ⟨.f,0⟩) (.lit 1)) 8⟩,
    ⟨8,.call 4 0⟩,
    ⟨9,.go 0⟩,
    ⟨10,.ret⟩,
    ⟨11,.ret⟩])
  let retHelper := Scene.mk 3 #[] (.flat #[⟨1,.ret⟩])
  let dialogHelper := Scene.mk 4 #[] (.flat #[⟨1,.dialog ⟨.f,1⟩⟩,⟨2,.ret⟩])
  Program.mk [caller,menu,retHelper,dialogHelper] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]

/-- A retry through a real call/return stack is found; a call that reaches a
dialog (another player input) before returning is not treated as an automatic
loop. -/
private def menuCrossCallScanTest : IO Unit := do
  let menu : Cursor := ⟨2,0⟩
  let sites := directLoopSites auditCrossCallProgram
  unless sites.any (fun s => s.menu == menu && s.index == 0) do
    throw (IO.userError "the cross-call retry was not found with a real return stack")
  if sites.any (fun s => s.menu == menu && s.index == 1) then
    throw (IO.userError "a dialog-gated path was accepted as an automatic retry")
  unless sites.all (fun s => s.menu == menu) do
    throw (IO.userError "the cross-call fixture produced an unrelated loop site")

/-- Inexpensive inventory guard: the actual program must retain exactly the ten
independently located physical loop cursors. -/
private def menuActualScanTest : IO Unit := do
  let sites := directLoopSites program
  let cursors := sites.foldl (fun found site => found.insert site.menu)
    ({} : Std.HashSet Cursor)
  unless cursors.size == 10 do
    throw (IO.userError s!"expected 10 distinct structural loop cursors, found {cursors.size}")

/-- With a reviewed wording match already established, the VM witness still has
to agree: a declared retry against an exit realization is a contradiction. -/
private def menuVMContradictionTest : IO Unit := do
  let hit : Hit := ⟨0,1,0⟩
  let exitRow : MenuOutcome := ⟨.exit,1,0,hit,⟨2,0⟩,#[]⟩
  let (status,message,_) := judgeOutcome "retry" #[exitRow]
  unless status == "ERROR" && (message.splitOn "declared retry").length > 1 do
    throw (IO.userError "the VM exit contradiction was not reported")

private def menuArrivalTest : IO Unit := do
  let menu := Op.menu ⟨.f,0⟩ #[⟨2,some 1⟩]
  for bridge in [Code.flat #[⟨3,.go 2⟩], Code.narration 1 3 1] do
    let scene := Scene.mk 1 #[] (.branch 1 (.flat #[⟨1,menu⟩])
      (.branch 1 bridge (.flat #[⟨4,menu⟩,⟨5,.go 0⟩])))
    let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
    let db ← indexOne p ⟨.steamDefault,#[(.enter 0,1),(.choose 0,1),(.advance,1),
      (.choose 0,1),(.advance,1)]⟩
    let rows := optionContinuations db ⟨1,0⟩ 0
    unless rows.size == 1 && rows.all (fun r => r.shape == .advance && r.steps == 1) do
      throw (IO.userError "arrival at another menu must finish the first option before the next input")
    let (status,_,_) := judgeOutcome "conditional-retry" rows
    unless status == "EVIDENCE_GAP" do
      throw (IO.userError "a later choice supplied a spurious retry witness")

private def menuTraceOrderTest : IO Unit := do
  let p := auditMenuProgram
  let table := auditMenus
  let enter : (Action × Nat) := (.enter 0,1)
  let callerAdvance : (Action × Nat) := (.advance,1)
  let truncated : Trace := ⟨.steamDefault,#[enter,callerAdvance,(.choose 1,1)]⟩
  let complete : Trace := ⟨.steamDefault,#[enter,callerAdvance,(.choose 1,1),
    (.advance,1),(.advance,1),(.advance,1)]⟩
  let retryThenExit : Trace := ⟨.steamDefault,#[enter,callerAdvance,(.choose 0,1),
    (.advance,1),(.advance,1),(.choose 1,1),(.advance,1),(.advance,1),(.advance,1)]⟩
  let statusOf := fun (db : Corpus) id =>
    (menuOutcomeFindings p table db #[]).find? (fun f => f.id == id) |>.map (·.status)
  let shortFirst ← Corpus.indexTapes p {} #[truncated,complete,retryThenExit]
  let fullFirst ← Corpus.indexTapes p {} #[complete,truncated,retryThenExit]
  let truncatedOnly ← Corpus.indexTapes p {} #[truncated]
  for (name,db) in [("short-first",shortFirst),("full-first",fullFirst)] do
    unless statusOf db "0002:1/2" == some "PASS" do
      throw (IO.userError s!"{name}: a complete trace after a truncated first choice was not used")
    unless statusOf db "0002:1/1" == some "PASS" do
      throw (IO.userError s!"{name}: a later exit was accepted as the retry outcome")
  unless statusOf truncatedOnly "0002:1/2" == some "EVIDENCE_GAP" do
    throw (IO.userError "a truncated continuation was accepted as a complete outcome")

/-- A persistent write and the mapped card can share one cursor. The write must
still prove the register change there; two unchanged visits must not pass, while
one genuine change proves both facts in a single execution. -/
private def persistentOrderTest : IO Unit := do
  let slot := Slot.mk .g 43
  let build (unchanged : Bool) : Program :=
    let initial := if unchanged then Op.set slot (.lit 1) else Op.set ⟨.f,1⟩ (.lit 1)
    let caller := Scene.mk 1 #[] (.flat #[
      ⟨1,initial⟩, ⟨2,.call 2 0⟩, ⟨3,.call 2 0⟩, ⟨4,.returnmenu⟩])
    let writer := Scene.mk 2 #[] (.flat #[⟨1,.set slot (.lit 1)⟩, ⟨2,.ret⟩])
    Program.mk [caller,writer] #[⟨1,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
  let point : Guide.ScriptPoint := {(default : Guide.ScriptPoint) with scene := "seen0002.ss", line := 1}
  let node : Guide.Node := {(default : Guide.Node) with id := "card", kind := "option", scriptPoints := some #[point], persistentPoints := some #[point]}
  let ch : Guide.Section := {(default : Guide.Section) with sectionId := "audit", nodes := #[node]}
  let setup := fun (p : Program) => do
    let c ← IO.ofExcept (catalog p #[ch] {})
    let claims ← IO.ofExcept (persistentClaims p #[ch] c)
    let some claim := claims.find? (·.key == "0002:1/G43")
      | throw (IO.userError "same-cursor fixture has no persistent claim")
    return (c,claim.bindings.filter (·.write.isSome))
  -- Two calls of the writer in one uninterrupted run, with the value preset.
  let p := build true
  let (c,bindings) ← setup p
  unless !bindings.isEmpty do throw (IO.userError "same-cursor fixture lost its write bindings")
  let moves := .enter 0 :: List.replicate 6 .advance
  let some target := replay p {} moves | throw (IO.userError "same-cursor fixture replay failed")
  let cert : Certificate := ⟨.steamDefault,[],moves,target⟩
  for b in bindings do
    if checkPersistent p c b cert then
      throw (IO.userError "an unchanged same-cursor write was accepted")
    if (completionCut p c b b.goals .steamDefault moves).isSome then
      throw (IO.userError "completionCut accepted an unchanged same-cursor write")
  -- One real change proves the write and the card in the same execution.
  let q := build false
  let (cq,goodBindings) ← setup q
  let good := .enter 0 :: List.replicate 3 .advance
  let some goodTarget := replay q {} good | throw (IO.userError "changing same-cursor replay failed")
  let goodCert : Certificate := ⟨.steamDefault,[],good,goodTarget⟩
  unless goodBindings.any (fun b => checkPersistent q cq b goodCert) do
    throw (IO.userError "a changing same-cursor write was rejected")
  unless goodBindings.any (fun b => (completionCut q cq b b.goals .steamDefault good).isSome) do
    throw (IO.userError "completionCut missed a changing same-cursor write")

/-- The school save supplies the referenced choice, but an excluded option in the
current run still disqualifies the claim. -/
private def savedExclusionTest : IO Unit := do
  let f833 := Slot.mk .f 833
  let g63 := Slot.mk .g 63
  let startScene := Scene.mk 1 #[] (.flat #[
    ⟨1,.set f833 (.lit 1)⟩, ⟨2,.jump 6514 0⟩])
  let saveScene := Scene.mk 6514 #[] (.flat #[
    ⟨738,.set g63 (.read f833)⟩,
    ⟨739,.returnmenu⟩])
  let choiceScene := Scene.mk 7000 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨2,.returnmenu⟩])
  let storyScene := Scene.mk 6800 #[] (.flat #[
    ⟨5,.menu ⟨.f,1⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨6,.event (.background 0)⟩,
    ⟨21,.set f833 (.read g63)⟩,
    ⟨22,.test (.bin .eq (.read f833) (.lit 1)) 4⟩,
    ⟨23,.returnmenu⟩,
    ⟨24,.returnmenu⟩])
  let p := Program.mk [startScene,saveScene,storyScene,choiceScene]
    #[⟨1,1,.lit 1⟩,⟨2,6800,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
  let opt0 : Observation := ⟨⟨7000,0⟩,some (.choose 0),none,none,0⟩
  let excl : Observation := ⟨⟨6800,0⟩,some (.choose 1),none,none,0⟩
  let guard : Observation := ⟨⟨6800,3⟩,none,
    some (.bin .eq (.read f833) (.lit 1),true),none,0⟩
  let n : Guide.Node := {(default : Guide.Node) with id := "after", kind := "selection", choiceRef := some ⟨"school","opt0"⟩, unlessChoice := some ⟨#[⟨"school","excl"⟩]⟩, scriptPoints := some #[{scene := "seen6800.ss", line := 22, branch := true}]}
  let ch : Guide.Section := {(default : Guide.Section) with sectionId := "after-story", nodes := #[n]}
  let c : Catalog := {
    chapters := ({} : Std.HashMap String Guide.Section).insert "after-story" ch
    nodes := ({} : Std.HashMap String Guide.Node).insert "after" n
    sectionsByNode := ({} : Std.HashMap String String)
      |>.insert "opt0" "school" |>.insert "excl" "school" |>.insert "after" "after-story"
    goals := ({} : Std.HashMap String (Array Observation))
      |>.insert "opt0" #[opt0] |>.insert "excl" #[excl] |>.insert "after" #[guard] }
  let run := fun (storyChoice : Nat) => do
    let steps := [.enter 0,.advance,.advance,.advance,.advance,
      .enter 1,.choose storyChoice,.advance,.advance]
    let some state := replay p {} steps | throw (IO.userError "saved-school fixture replay failed")
    let moves := steps.foldl (fun ms a => push ms a) []
    let path : Path := ⟨state,moves⟩
    let atGuard := fun (pos : Cursor) => if pos == guard.cursor then #[path] else #[]
    let cert : Certificate := ⟨.steamDefault,steps,[.advance],(replay p {} (steps ++ [.advance])).get!⟩
    return (precedingChoice p c n true atGuard,cert)
  let (excluded,cert) ← run 1
  match excluded with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "a skipped school choice ignored the excluded current option")
  let (allowed,allowedCert) ← run 0
  match allowed with
  | .ok _ => pure ()
  | .error why => throw (IO.userError s!"the valid skipped school choice was rejected: {why}")
  let task := (historyTasks p c ch n {only := some .history}).find? (·.key == ("includesSkipped","after"))
  let some task := task | throw (IO.userError "missing saved skip task")
  if task.accepts cert then
    throw (IO.userError "the saved skip task accepted an excluded current option")
  unless task.accepts allowedCert do
    throw (IO.userError "the saved skip task rejected the valid current run")

  -- Change only the archive copy. The same school option and guard are
  -- replayable in both programs, but only a real save can supply the visit.
  let school := Scene.mk 7000 #[] (.flat #[
    ⟨1,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨2,.set f833 (.lit 1)⟩, ⟨3,.jump 6514 0⟩])
  for save in [false,true] do
    let source := if save then Expr.read f833 else .lit 1
    let writer := Scene.mk 6514 #[] (.flat #[⟨738,.set g63 source⟩,⟨739,.returnmenu⟩])
    let vm := Program.mk [school,writer,storyScene]
      #[⟨1,7000,.lit 1⟩,⟨2,6800,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
    let steps := [.enter 0,.choose 0,.advance,.advance,.advance,.advance,
      .enter 1,.choose 0,.advance,.advance]
    let some (s,m) := withHistory vm {} {} steps | throw (IO.userError "archive fixture failed")
    let some target := transition vm s .advance | throw (IO.userError "missing archive guard")
    let some selected := (historyTasks vm c ch n {only := some .history}).find? (·.key.1 == "choiceRef")
      | throw (IO.userError "missing saved choice task")
    let some reject := selected.rejectsAtGuard | throw (IO.userError "missing archive precheck")
    unless reject m == !save &&
        savedVisit vm #[opt0] opt0 guard ⟨.steamDefault,steps,[.advance],target⟩ == save &&
        !selected.accepts ⟨.steamDefault,steps,[.advance],target⟩ do
      throw (IO.userError "archive precheck replaced or disagreed with the counterfactual checker")

/-- The award completion must replay the legal suffix and end on its declared
target; passing the later guard halfway through is not enough. -/
private def completedAwardTest : IO Unit := do
  let flag := Slot.mk .g 15
  let light := Slot.mk .g 0
  let clear := Expr.bin .eq (.read flag) (.lit 0)
  let awardScene := Scene.mk 1 #[] (.flat #[
    ⟨1,.syscom true⟩,
    ⟨2,.test clear 4⟩,
    ⟨3,.set flag (.lit 1)⟩,
    ⟨4,.set light (.bin .add (.read light) (.lit 1))⟩,
    ⟨5,.nar none⟩,
    ⟨6,.returnmenu⟩])
  let guardScene := Scene.mk 2 #[] (.flat #[
    ⟨1,.test (.bin .eq (.read flag) (.lit 1)) 3⟩,
    ⟨2,.returnmenu⟩,
    ⟨3,.returnmenu⟩])
  let p := Program.mk [awardScene,guardScene]
    #[⟨1,1,.lit 1⟩,⟨2,2,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
  let lightNode : Guide.Node := {(default : Guide.Node) with id := "light", kind := "option", scriptPoints := some #[{scene := "seen1.ss", line := 4}]}
  let ending : Guide.Node := {(default : Guide.Node) with id := "ending", kind := "quit", scriptPoints := some #[{scene := "seen1.ss", line := 6},{scene := "seen2.ss", line := 1}]}
  let award : Guide.ClearAward := ⟨"seen1.ss",3,15,"light"⟩
  let ch : Guide.Section := {(default : Guide.Section) with sectionId := "audit", nodes := #[lightNode,ending], clearAwards := some #[award], edges := #[⟨"award-ending","light","ending",none⟩]}
  let c ← IO.ofExcept (catalog p #[ch] {})
  let (_,bindings) ← IO.ofExcept (clearAwardBindings p c ch award)
  let some binding := bindings[0]? | throw (IO.userError "completed-award fixture lost its binding")
  let moves := [.enter 0,.advance,.advance,.advance,.advance,.advance,.advance,
    .enter 1,.advance,.advance]
  let some target := replay p {} moves | throw (IO.userError "completed-award replay failed")
  let guard : Observation := ⟨⟨2,0⟩,none,
    some (.bin .eq (.read flag) (.lit 1),true),none,0⟩
  let cert : Certificate := ⟨.steamDefault,[],moves,target⟩
  unless completedAward p c ch binding "ending" guard cert do
    throw (IO.userError "a legal completed award was rejected")
  let forged : Certificate := {cert with target := (replay p {} moves.dropLast).get!}
  if completedAward p c ch binding "ending" guard forged then
    throw (IO.userError "completedAward ignored a forged endpoint")
  let badSuffix : Certificate := {cert with actions := moves ++ [.advance]}
  if completedAward p c ch binding "ending" guard badSuffix then
    throw (IO.userError "completedAward accepted an illegal suffix")

/-- The live report and a raw-cache replay must produce the same final-corpus
rows, including the downstream hidden outcomes. This is the report path, so a
stale expansion cache cannot keep a PASS that the saved corpus does not. -/
private def reportRoundTripTest (sections : Array Guide.Section) (table : Guide.Menus) :
    IO Unit := do
  let opts : VerifyOptions := {sectionId := some "nagisa", only := some .persistent}
  IO.FS.withTempDir fun dir => do
    let file := dir / "corpus.json"
    let live ← verifyBook program sections table {opts with saveCorpus := some file}
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let saved ← IO.ofExcept (fromJson? (α := Array Trace) json)
    if saved.isEmpty then throw (IO.userError "scoped discovery saved no traces")
    let read ← verifyBook program sections table {opts with corpus := some file}
    let rows := fun (r : Report) => r.results.toList.map fun f => (f.kind,f.id,f.status)
    unless rows live == rows read do
      throw (IO.userError "live and raw-cache reports disagree on the final corpus")
    let hidden := live.results.filter (·.kind == "hiddenOutcome")
    if hidden.isEmpty || hidden.any (·.status != "PASS") then
      throw (IO.userError "scoped discovery did not prove the hidden outcomes")
    writeTapes #[] file
    let empty ← verifyBook program sections table {opts with corpus := some file}
    unless empty.results.any (fun f => f.status == "EVIDENCE_GAP" &&
        live.results.any (fun g => g.kind == f.kind && g.id == f.id && g.status == "PASS")) do
      throw (IO.userError "an empty explicit corpus inherited live evidence")

private def scopedHistoryTest (sections : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let report ← verifyBook program sections table {sectionId := some "gunfight", only := some .history}
  unless report.results.any (·.kind == "choiceRef") && report.results.all (·.status == "PASS") do
    throw (IO.userError "scoped gunfight history did not prove every declared claim")

/-- Declare a new direct edge in its own two-card section. Reversing the edge
must lose its witness even though both source mappings remain reachable. -/
private def addedClaimTest (sections : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) : IO Unit := do
  let card := fun id line =>
    ({id, kind := "option", jumps := #[], routeBadges := #[],
      scriptPoints := some #[{scene := "seen0414.ss",line}]} : Guide.Node)
  let sectionId := "maintenance"
  let src := card "maintenance-start" 28
  let dst := card "maintenance-next" 697
  let opts : VerifyOptions := {sectionId := some sectionId, only := some .graph}
  let baseCh : Guide.Section := {sectionId, route := "", subgraphs := #[], nodes := #[src,dst], edges := #[]}
  let c ← IO.ofExcept (catalog program (sections.push baseCh) table)
  let srcPos ← IO.ofExcept (atLine program 414 28)
  let dstPos ← IO.ofExcept (atLine program 414 697)
  let afterPos ← IO.ofExcept (atLine program 414 720)
  let relevant := match db.pool[afterPos]? with
    | some pts =>
      if pts.isEmpty then db.traces
      else #[Trace.ofPath pts[0]!.path]
    | none => db.traces
  let indexed ← Corpus.indexTapes program (tags program #[baseCh] c) relevant
  unless indexed.pool.contains srcPos && indexed.pool.contains dstPos do
    throw (IO.userError "scoped trace did not reach both synthetic maintenance cards")
  for reverse in [false,true] do
    let edge : Guide.Edge := {
      id := "new-edge", fromId := if reverse then dst.id else src.id
      to := if reverse then src.id else dst.id}
    let ch : Guide.Section := {baseCh with edges := #[edge]}
    let report ← verifyBookWithCorpus program (sections.push ch) table opts indexed
    let some row := report.results.find? (fun f => f.kind == "edge" && f.id == "maintenance/new-edge")
      | throw (IO.userError "newly declared edge missing from the production report")
    unless (if reverse then ["ERROR","EVIDENCE_GAP"].contains row.status else
        row.status == "PASS" && row.steps.any (· > 0)) do
      throw (IO.userError s!"new edge reverse={reverse}: {row.status} {row.message}")

/-- Run each mutation through the strict CLI and read back its serialized
report. Each fixture owns its files, including the restoration sequence. -/
private def withConditionReplay (sections : Array Guide.Section) (table : Guide.Menus)
    (test : (String → Guide.Node → IO (Bool × Report)) → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "short.json"
    let report := dir / "history.json"
    writeTapes #[{names := .steamDefault, moves := #[(.enter 0,1),(.advance,308),(.choose 0,1)]}] file
    test fun sectionId n => do
      let opts : VerifyOptions := {
        sectionId := some sectionId, only := some .history
        strict := true, corpus := some file, output := some report.toString }
      let book := sections.map fun ch =>
        if ch.sectionId == sectionId then {ch with nodes := ch.nodes.map fun card =>
          if card.id == n.id then n else card} else ch
      let rejected ← try
        verifyAll program opts book table
        pure false
      catch e =>
        unless e.toString.endsWith "guide verification failed" do throw e
        pure true
      let json ← IO.ofExcept (Json.parse (← IO.FS.readFile report))
      let rows ← IO.ofExcept (fromJson? (α := Report) json)
      return (rejected, rows)

private def conditionStatuses (nodeId : String) (rows : Report) :=
  (rows.results.filter fun r => r.kind == "conditionRef" && r.id == nodeId).map (·.status)

/-- Removing a historical dependency may not erase the verifier's finding.
Run the strict CLI path, including its failure decision and serialized report. -/
private def conditionRefDeletionTest (sections : Array Guide.Section) (table : Guide.Menus) :
    IO Unit := do
  let sectionId := "public/apr-15"
  let nodeId := "apr15_0230"
  let some chapter := sections.find? (·.sectionId == sectionId)
    | throw (IO.userError "missing April 15 condition deletion fixture")
  let some original := chapter.nodes.find? (·.id == nodeId)
    | throw (IO.userError "missing condition deletion fixture node")
  unless original.conditionRef.isSome && original.conditionBasis.isNone do
    throw (IO.userError "expected the April 15 condition to declare a historical dependency")
  withConditionReplay sections table fun replayCase => do
    let run := fun (n : Guide.Node) => do
      let (rejected, rows) ← replayCase sectionId n
      -- Retiring the parent never retires either answer or the courtyard bypass.
      -- These independent gaps must still make the short replay fail strict mode.
      for (kind,id) in [("choiceRef","apr15_0240"), ("choiceRef","apr15_0250"),
          ("includesSkipped","apr15_0250")] do
        unless rows.results.any (fun r => r.kind == kind && r.id == id && r.status == "EVIDENCE_GAP") do
          throw (IO.userError s!"missing independent {kind} obligation for {id}")
      return (rejected, conditionStatuses nodeId rows)
    let baseline ← run original
    unless baseline == (true, #["EVIDENCE_GAP"]) do
      throw (IO.userError "short corpus unexpectedly proved the original condition")
    let removed := {original with conditionRef := none}
    unless (← run removed) == (true, #["ERROR"]) do
      throw (IO.userError "deleting the historical binding hid an obligation")
    unless (← run original) == baseline do
      throw (IO.userError "restoring the historical binding did not restore the original report")
    unless (← run {removed with conditionBasis := some .retired}) == (true, #[]) do
      throw (IO.userError "an explicit retirement did not remove the historical obligation")
    unless (← run {original with conditionBasis := some .retired}) == (true, #["ERROR"]) do
      throw (IO.userError "condition basis masked an existing historical obligation")

/-- Adding a handwritten `conditionBasis` alongside `conditionFormula` or
removing all condition classifiers must produce a strict `ERROR`. -/
private def conditionBasisFormulaConflictTest (sections : Array Guide.Section) (table : Guide.Menus) :
    IO Unit := do
  withConditionReplay sections table fun replayCase => do
    for (sectionId, nodeId) in [("kotomi", "kotomi_0650"), ("after-story", "after_story_0460")] do
      let some chapter := sections.find? (·.sectionId == sectionId)
        | throw (IO.userError s!"missing condition basis fixture section {sectionId}")
      let some original := chapter.nodes.find? (·.id == nodeId)
        | throw (IO.userError s!"missing condition basis fixture node {nodeId}")
      unless original.conditionFormula.isSome && original.conditionBasis.isNone do
        throw (IO.userError s!"expected {nodeId} to carry conditionFormula without conditionBasis")
      let run := fun (n : Guide.Node) => do
        let (rejected, rows) ← replayCase sectionId n
        return (rejected, conditionStatuses nodeId rows)
      unless (← run {original with conditionBasis := some .sourceGuard}) == (true, #["ERROR"]) do
        throw (IO.userError s!"{nodeId}: conditionBasis alongside conditionFormula was not rejected")
      let missing := {original with conditionFormula := none, conditionRef := none, conditionBasis := none}
      unless (← run missing) == (true, #["ERROR"]) do
        throw (IO.userError s!"{nodeId}: condition missing ref, formula, and basis was not rejected")

/-- `openGaps` and `refreshOpenGaps` must produce the exact same `EVIDENCE_GAP`
key set as a full from-scratch `checkDomains` pass on both a partial corpus and
an expanded corpus. -/
private def incrementalGapsEquivalenceTest (sections : Array Guide.Section) (table : Guide.Menus)
    (c : Catalog) (db : Corpus) : IO Unit := do
  let p := program
  let opts : VerifyOptions := {sectionId := some "nagisa"}
  let chapters := sections.filter fun ch => opts.sectionMatches ch.sectionId
  let nodeIds := Std.HashSet.ofList ((chapters.flatMap (·.nodes)).toList.map (·.id))
  let refs := table.refs.fold (fun acc node ids =>
    if nodeIds.contains node then ids.foldl (·.insert ·) acc else acc) ({} : Std.HashSet String)
  let scopedTable := {table with
    bindings := table.bindings.filter fun m => nodeIds.contains m.parentId || refs.contains m.scriptMenuId
    hidden := table.hidden.filter fun m => m.sectionId == opts.sectionId || m.parentId.any nodeIds.contains
    nodeAvailability := table.nodeAvailability.fold (fun acc node spec =>
      if nodeIds.contains node then acc.insert node spec else acc) {}}
  let menus := scopedMenus p scopedTable true
  let claims ← IO.ofExcept (persistentClaims p chapters c)
  let claims := claims.filter fun claim => !claim.bindings.isEmpty
  let idx := watchLight p (tags p sections c scopedTable)
  let tasks := workItems p sections c claims menus opts
  let graph := idx.graph p
  let (scopedTable,locale) ← loadMenuOutcomes "../data/locales" sections scopedTable
  let locale := locale.filter fun row =>
    refs.contains row.scriptMenuId || scopedTable.bindings.any (·.scriptMenuId == row.scriptMenuId)
  let languages ← loadLocaleLanguages "../data/locales"
  let lights := opts.lights sections
  let partialBase ← Corpus.indexTapes p idx (db.traces.extract 0 (min 20 db.traces.size))
  let (partialDb, cache, partialDownstream) ←
    downstream p graph c sections scopedTable idx partialBase true true lights {}
  -- Keep the oracle independent: rebuild its tasks, proofs, and domain rows.
  let compareGaps (label : String) (sample : Corpus)
      (incremental : Proved → IO (Array (String × String))) := do
    let oracle ← IO.asTask (prio := .dedicated) (verifyBookWithCorpus p sections table opts sample)
    let computed ← (do
      let (proved, _) ← replayProofsDetailed p tasks sample
      incremental proved).toBaseIO
    let report ← IO.wait oracle >>= IO.ofExcept
    let expected := report.results.foldl (fun acc f =>
      if f.status == "EVIDENCE_GAP" then acc.insert (f.kind, f.id) else acc) ({} : Std.HashSet _)
    let gaps ← IO.ofExcept computed
    let actual := Std.HashSet.ofList gaps.toList
    unless actual.size == expected.size && actual.toList.all expected.contains do
      throw (IO.userError s!"{label} disagreed with checkDomains ({actual.size} vs {expected.size})")
    return (gaps, actual.size)
  let (initialGaps, initialSize) ← compareGaps "openGaps" partialDb fun proved =>
    openGaps p graph c sections chapters scopedTable menus claims locale languages
      partialDb proved partialDownstream opts
  if initialSize == 0 then
    throw (IO.userError "partial nagisa corpus unexpectedly had zero EVIDENCE_GAP rows")
  let (expandedDb, _, fullDownstream) ←
    downstream p graph c sections scopedTable idx db true true lights cache
  let (_, refreshedSize) ← compareGaps "refreshOpenGaps" expandedDb fun proved =>
    refreshOpenGaps p graph c sections chapters scopedTable menus claims locale languages
      expandedDb proved fullDownstream opts initialGaps
  unless refreshedSize < initialSize do
    throw (IO.userError "refreshOpenGaps did not close any open gaps on the expanded corpus")
  -- A missing positive witness leaves the contribution and its stronger
  -- requirement open separately. Replaying the witness must close both.
  let badgeOpts : VerifyOptions := {only := some .badges, sectionId := some "public/apr-15"}
  let day := c.chapters["public/apr-15"]!
  let id := "apr15_0170/0:Baseball"
  let proof ← replayProofs p (optionGroupTasks p c day) db
  let missing := proof.erase ("optionGroup", id)
  let expected := #[("optionGroup", id), ("optionGroupRole", id)]
  let gaps ← openGaps p graph c sections #[day] table #[] #[] #[] #[] db missing #[] badgeOpts
  let refreshed ← refreshOpenGaps p graph c sections #[day] table #[] #[] #[] #[] db proof #[] badgeOpts expected
  unless expected.all gaps.contains && refreshed.isEmpty do
    throw (IO.userError "incremental event role gaps must follow the checked contribution")

/-- Verify `scanInputs` with `trackCoverage := false` and pre-allocated fork arrays
produces identical `InputPrefix` and fork arrays to `trackCoverage := true`. -/
private def scanInputsOptimizationTest : IO Unit := do
  let choices3 : Array Choice := #[⟨0, some 0⟩, ⟨1, some 1⟩, ⟨2, some 2⟩]
  let choices2 : Array Choice := #[⟨0, some 0⟩, ⟨1, some 1⟩]
  let code := Code.flat #[
    ⟨1, .menu ⟨.f, 0⟩ choices3⟩,
    ⟨2, .test (.bin .eq (.read ⟨.f, 0⟩) (.lit 0)) 3⟩,
    ⟨3, .set ⟨.g, 1⟩ (.lit 1)⟩,
    ⟨4, .menu ⟨.f, 1⟩ choices2⟩,
    ⟨5, .dialog ⟨.f, 2⟩⟩,
    ⟨6, .returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1, 1, .lit 1⟩], ⟨.g, 0⟩, #[], #[]⟩
  let tag : Tag := ⟨"sec", { id := "c1", site := ⟨⟨1, 3⟩, some (.choose 0), none, none, 0⟩ }, #[]⟩
  let idx : Tags := ({ historySites := Std.HashSet.ofList [⟨1, 0⟩] } : Tags).withSites
    (({} : CardTags).insert ⟨1, 3⟩ #[tag])
  let graph := idx.graph p
  let some start := ({} : Path).step p (.enter 0)
    | throw (IO.userError "scanInputsOptimizationTest: failed to enter scene 1")
  let tape : InputTape := (({} : InputTape)
    |>.insert ⟨1, 0⟩ #[.choose 0, .choose 1, .choose 2]
    |>.insert ⟨1, 3⟩ #[.choose 0])
  let run : InputRun := { start := ⟨start, {}, {}, {}⟩, tape }
  let (stopCov, seenCov, forksCov) := scanInputs p graph idx run {} true false none (trackCoverage := true)
  let (stopNoCov, seenNoCov, forksNoCov) := scanInputs p graph idx run {} true false none (trackCoverage := false)
  unless !seenCov.isEmpty && seenNoCov.isEmpty do
    throw (IO.userError s!"trackCoverage := false should skip coverage (cov={seenCov.size}, noCov={seenNoCov.size})")
  unless stopCov.path.state == stopNoCov.path.state && stopCov.path.moves == stopNoCov.path.moves do
    throw (IO.userError "scanInputs path mismatch between trackCoverage true/false")
  unless stopCov.played.toList == stopNoCov.played.toList do
    throw (IO.userError "scanInputs played mismatch between trackCoverage true/false")
  unless stopCov.previous.toList == stopNoCov.previous.toList do
    throw (IO.userError "scanInputs previous mismatch between trackCoverage true/false")
  let memKey (m : Choices) := m.current.map fun (s, i) => (s.cursor, i)
  unless memKey stopCov.memory == memKey stopNoCov.memory do
    throw (IO.userError "scanInputs memory mismatch between trackCoverage true/false")
  unless forksCov.size == forksNoCov.size && forksCov.size == 4 do
    throw (IO.userError s!"scanInputs fork count mismatch: cov={forksCov.size}, noCov={forksNoCov.size}")
  for (f1, f2) in forksCov.zip forksNoCov do
    unless f1.start.path.state == f2.start.path.state &&
        f1.start.path.moves == f2.start.path.moves &&
        f1.start.played.toList == f2.start.played.toList &&
        f1.start.previous.toList == f2.start.previous.toList &&
        f1.tape.toList == f2.tape.toList do
      throw (IO.userError "scanInputs fork mismatch between trackCoverage true/false")
  -- Verify pre-allocated `changed` tape preserves tail elements at ⟨1, 0⟩.
  let c0 : Cursor := ⟨1, 0⟩
  let fork0Tape := forksNoCov[0]!.tape[c0]?.getD #[]
  unless fork0Tape == #[.choose 1, .choose 1, .choose 2] do
    throw (IO.userError s!"unexpected fork tape at ⟨1, 0⟩: {repr fork0Tape}")

/-- Verify `transferPlansIO` returns the exact same first-in-order witness as
sequential `transferPlans` across duplicate `titleKeyState` entries and both
`titleStateOnly` and history-sensitive checkers. -/
private def transferPlansIOTest : IO Unit := do
  let choices2 : Array Choice := #[⟨0, some 0⟩, ⟨1, some 1⟩]
  let setupCode := Code.flat #[
    ⟨1, .menu ⟨.f, 0⟩ choices2⟩,
    ⟨2, .test (.bin .eq (.read ⟨.f, 0⟩) (.lit 0)) 4⟩,
    ⟨3, .set ⟨.g, 1⟩ (.lit 1)⟩,
    ⟨4, .returnmenu⟩,
    ⟨5, .set ⟨.g, 1⟩ (.lit 1)⟩,
    ⟨6, .set ⟨.g, 3⟩ (.lit 1)⟩,
    ⟨7, .returnmenu⟩]
  let targetCode := Code.flat #[
    ⟨1, .menu ⟨.f, 1⟩ choices2⟩,
    ⟨2, .set ⟨.g, 2⟩ (.read ⟨.f, 1⟩)⟩,
    ⟨3, .set ⟨.f, 2⟩ (.read ⟨.g, 3⟩)⟩,
    ⟨4, .nameCheck ⟨.f, 3⟩ 0 false⟩,
    ⟨5, .test (.bin .or (.read ⟨.f, 2⟩) (.read ⟨.f, 3⟩)) 6⟩,
    ⟨6, .menu ⟨.f, 4⟩ choices2⟩,
    ⟨7, .returnmenu⟩]
  let p : Program := ⟨
    [Scene.mk 1 #[] setupCode, Scene.mk 2 #[] targetCode],
    #[⟨1, 1, .lit 1⟩, ⟨2, 2, .bin .eq (.read ⟨.g, 1⟩) (.lit 1)⟩],
    ⟨.g, 0⟩, #[], #[1]⟩
  let graph := buildGraph p #[]
  let replayMoves (actions : List Action) : IO Path := do
    let some path := actions.foldlM (fun acc a => acc.step p a) ({} : Path)
      | throw (IO.userError "transferPlansIOTest: invalid action sequence")
    return path
  -- t0: g1 = 1 (5 moves), t1: g1 = 1 & g3 = 1 (distinct titleKeyState, 6 moves), t2: g1 = 1 (10 moves, same key as t0).
  let tIneligible : Path := {}
  let t0 ← replayMoves [.enter 0, .choose 0, .advance, .advance, .advance]
  let t1 ← replayMoves [.enter 0, .choose 1, .advance, .advance, .advance, .advance]
  let t2 ← replayMoves [.enter 0, .choose 0, .advance, .advance, .advance,
                         .enter 0, .choose 0, .advance, .advance, .advance]
  unless titleKeyState p t0.state == titleKeyState p t2.state do
    throw (IO.userError "transferPlansIOTest: expected t0 and t2 to share titleKeyState")
  unless titleKeyState p t0.state != titleKeyState p t1.state do
    throw (IO.userError "transferPlansIOTest: expected t0 and t1 to have distinct titleKeyState")
  -- Donor trace enters scene 2 from t0 and picks option 1.
  let donorPath ← replayMoves [.enter 0, .choose 0, .advance, .advance, .advance,
                                .enter 1, .choose 1, .advance, .advance, .advance, .advance, .advance]
  let db0 ← indexOne p (Trace.ofPath donorPath)
  let db : Corpus := { db0 with titles := #[tIneligible, t0, t1, t2] }
  -- Only the menu is indexed as a checkpoint with empty tags.
  let goal : Observation := ⟨⟨2, 0⟩, some (.choose 1), none, none, 0⟩
  let assertEq (label : String) (accept : Path → Nat → Bool) (titleStateOnly : Bool)
      (plans : List (List Observation) := [[goal]]) (input := db) (reachable := true) : IO Unit := do
    let expected := transferPlans p graph input plans accept
    let #[actual] ← transferPlansIO p graph input #[⟨plans, accept, titleStateOnly⟩]
      | throw (IO.userError "missing transfer result")
    unless expected.isSome == reachable do
      throw (IO.userError s!"transferPlans ({label}) did not exercise the intended outcome")
    match expected, actual with
    | none, none => pure ()
    | some e, some a =>
      unless e.state == a.state && e.moves == a.moves do
        throw (IO.userError s!"transferPlansIO ({label}) witness mismatch:\nexpected moves={repr e.moves}\nactual moves={repr a.moves}")
    | _, _ =>
      throw (IO.userError s!"transferPlansIO ({label}) presence mismatch: expected={expected.isSome}, actual={actual.isSome}")
  -- 1. titleStateOnly accepts representative t0.
  assertEq "titleStateOnly" (fun _ _ => true) true
  -- 2. history-sensitive accepts t0 directly.
  assertEq "history-t0" (fun _ _ => true) false
  -- 3. history-sensitive rejects t0, accepts both t1 and t2 -> must pick t1 (not t2).
  let t0Len := t0.moves.foldl (fun k x => k + x.2) 0
  assertEq "history-t1-beats-t2" (fun _ cut => cut > t0Len + 1) false
  -- 4. history-sensitive rejects t0 and t1, accepts only t2.
  let t1Len := t1.moves.foldl (fun k x => k + x.2) 0
  assertEq "history-t2-only" (fun _ cut => cut > t1Len + 1) false
  assertEq "reject-entire-group" (fun _ cut => cut == t1Len + 1) false
  -- 5. no match.
  assertEq "no-match" (fun _ _ => false) false (reachable := false)
  -- The first group's structural failure must not hide a later group with
  -- different predicates, a persistent read in a write, or a custom name.
  let enabled := some (Expr.read ⟨.g, 3⟩, true)
  let accept := fun (_ : Path) (_ : Nat) => true
  assertEq "branch" accept true [[{goal with branch := enabled}]]
  assertEq "scope" accept true [[{goal with scope := enabled}]]
  let later := {goal with cursor := ⟨2, 5⟩}
  assertEq "persistent-copy" accept true [[goal, later]]
  let named := {t0 with state := {t0.state with names := .custom 0}}
  assertEq "name-check" accept true [[goal, later]] {db with titles := #[t0, named]}
  -- Both donors visit the later menu. Their recorded earlier choices
  -- produce different writes, so the first donor's miss cannot be shared.
  let donor := fun i => replayMoves [.enter 0, .choose 1, .advance, .advance, .advance, .advance,
    .enter 1, .choose i, .advance, .advance, .advance, .advance, .choose 1, .advance]
  let pair ← IO.ofExcept (({} : Corpus).add p {} (← donor 1))
  let pair ← IO.ofExcept (pair.add p {} (← donor 0))
  let second := {later with branch := some (.read ⟨.g, 2⟩, false)}
  let input := {pair with titles := #[t0, t1]}
  assertEq "second-donor" accept true [[second]] input
  assertEq "donor-before-plan" accept true [[second], [later]] input
  -- A shared block table must stop at both requests' goals. Success on
  -- donor zero for one request must not cancel donor one for the other.
  let requests : Array TransferRequest := #[⟨[[second]], accept, true⟩, ⟨[[goal]], accept, false⟩]
  let actual ← transferPlansIO p graph input requests
  let expected := requests.map fun r => (transferPlans p graph input r.plans r.accept).map (·.moves)
  unless expected.all Option.isSome && actual.map (·.map (·.moves)) == expected do
    throw (IO.userError "batched transfers changed declaration or donor priority")

private def formulaRefutationTest (sections : Array Guide.Section) (c : Catalog) : IO Unit := do
  for n in sections.flatMap (·.nodes) do
    if n.conditionFormula.isSome && (formulaTasks program c n).size != 2 then
      throw (IO.userError s!"refuted a real formula outcome at {n.id}")
  let gate := c.nodes["after_story_0460"]!
  let full := Guide.ConditionFormula.orbs (some 13) none none
  let tooMany := Guide.ConditionFormula.orbs (some 14) none none
  let impossible : Array Guide.ConditionFormula := #[
    tooMany, .orbs (some 11) (some 12) (some 13), .orbs none (some 10) none,
    .all #[full, .not (.flag 7)], .all #[.flag 45, .not (.flag 43)],
    .any #[tooMany, .all #[.flag 33, .not (.flag 32)]],
    .atLeast 2 #[.flag 32, .not (.flag 2), tooMany]]
  for f in impossible do
    let bad := {gate with conditionFormula := some f}
    unless !(formulaTasks program c bad).any (·.key.2 == s!"{bad.id}/true") &&
        (formulaFindings program c bad {}).any (·.status == "ERROR") do
      throw (IO.userError s!"impossible formula reached search: {repr f}")
  let must := {gate with conditionFormula := some (.any #[.not tooMany, .flag 7])}
  unless refuteReachableFormula program c must false do
    throw (IO.userError "missed impossible false formula outcome")
  for node in sections.flatMap (·.nodes) do
    if node.skippedOnly == some true && refuteSkippedOnly program c node then
      throw (IO.userError s!"refuted a real skipped-only witness at {node.id}")
  let flipped := {c.nodes["after_story_0541"]! with conditionFormula := some (.flag 7)}
  let wrongCount := {c.nodes["after_story_1620"]! with conditionFormula := some (.orbs none none (some 12))}
  unless (formulaTasks program c flipped).isEmpty &&
      refuteFormula c wrongCount true && !refuteFormula c wrongCount false &&
      (formulaFindings program c flipped {}).any (·.status == "ERROR") do
    throw (IO.userError "incorrect formula refutation or search admission")
  let n := {(default : Guide.Node) with id := "test", conditionFormula := some (.flag 7)}
  let arm := {(default : Guide.Node) with id := "arm", scriptPoints := some #[
    {(default : Guide.ScriptPoint) with scene := "seen0001.ss", line := 2, branch := true}]}
  let ch := {(default : Guide.Section) with
    sectionId := "fixture", nodes := #[n,arm],
    edges := #[⟨"edge",n.id,arm.id,none⟩]}
  let slot := Slot.mk .g 7
  for k in [0,1] do
    let scene := Scene.mk 1 #[] (.flat #[⟨1,.set slot (.lit 1)⟩,
      ⟨2,.test (.bin .eq (.read slot) (.lit k)) 3⟩, ⟨3,.ret⟩, ⟨4,.ret⟩])
    let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
    let mapped ← IO.ofExcept (catalog p #[ch] {})
    let some target := replay p {} [.enter 0,.advance,.advance]
      | throw (IO.userError "guard fixture failed to replay")
    let cert : Certificate := {history := [.enter 0,.advance], actions := [.advance], target}
    unless refuteFormula mapped n true == (k == 0) &&
        checkFormulaWitness p mapped n true cert == (k == 1) do
      throw (IO.userError "changing the VM test did not invalidate the refutation")
  -- A cached disagreement must be replayed against the current writer.
  let independent := {n with conditionFormula := some (.flag 8)}
  let other := {arm with id := "other", scriptPoints := some #[
    {(default : Guide.ScriptPoint) with scene := "seen0001.ss", line := 2, branch := false}]}
  let pair := {ch with
    nodes := #[independent,arm,other],
    edges := ch.edges.push ⟨"else",n.id,other.id,none⟩}
  let db : Corpus := {
    traces := #[⟨.steamDefault, #[(.enter 0,1),(.advance,2)]⟩]
    formulaHits := .ofList [(arm.id, #[⟨⟨2,3,0⟩,⟨1,1⟩,some true,{},0⟩])] }
  for k in [0,1] do
    let scene := Scene.mk 1 #[] (.flat #[⟨1,.set ⟨.g,8⟩ (.lit k)⟩,
      ⟨2,.test (.bin .eq (.read slot) (.lit 0)) 3⟩, ⟨3,.ret⟩, ⟨4,.ret⟩])
    let vm := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
    let mapped ← IO.ofExcept (catalog vm #[pair] {})
    let some opposite := (formulaTasks vm mapped independent).find? (·.key.2 == "test/false")
      | throw (IO.userError "missing formula counterexample task")
    unless opposite.covered db == (k == 0) do
      throw (IO.userError "a stale formula counterexample retired the opposite witness")
  -- A new counter writer invalidates the invariant and supplies a real witness.
  let bound := {n with conditionFormula := some tooMany}
  let skipped := {arm with skippedOnly := some true}
  for mutate in [false,true] do
    let writer : Slot := if mutate then ⟨.g,0⟩ else ⟨.f,0⟩
    let scene := Scene.mk 1 #[] (.flat #[⟨1,.set writer (.lit 14)⟩,
      ⟨2,.test (.bin .ge (.read ⟨.g,0⟩) (.lit 14)) 3⟩, ⟨3,.ret⟩, ⟨4,.ret⟩])
    let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
    let mapped ← IO.ofExcept (catalog p #[{ch with nodes := #[bound,skipped]}] {})
    let some target := replay p {} [.enter 0,.advance,.advance]
      | throw (IO.userError "counter fixture failed to replay")
    let cert : Certificate := {history := [.enter 0,.advance], actions := [.advance], target}
    unless refuteReachableFormula p mapped bound true == !mutate &&
        refuteSkippedOnly p mapped skipped == !mutate &&
        checkFormulaWitness p mapped bound true cert == mutate &&
        checkSkippedOnlyWitness p mapped skipped "absent" cert == mutate do
      throw (IO.userError "counter write invalidation disagreed with legal VM replay")

private def choiceImpactTest (sections : Array Guide.Section) (c : Catalog) : IO Unit := do
  for ch in sections do
    for row in optionGroupFindings program c ch {} do
      if row.status == "ERROR" then
        throw (IO.userError s!"refuted a real option group at {row.id}")
  -- Swap one answer to skip either a counter write or the next required menu.
  let checkSwap := fun (node : String) (index : Nat) (sibling : String) (events : List String) => do
    let ch := c.chapters[c.sectionsByNode[node]!]!
    let bad := {ch with nodes := ch.nodes.map fun n =>
      if n.id != node then n else
      {n with comment := n.comment.map fun cm =>
        {cm with optionGroups := cm.optionGroups.map fun groups =>
          groups.modify 0 fun group =>
            {group with choices := group.choices.modify index fun choice =>
              {choice with choiceRef := {choice.choiceRef with nodeId := sibling}}}}}}
    let tasks := optionGroupTasks program c bad
    let rows := optionGroupFindings program c bad {}
    for event in events do
      let id := s!"{node}/0:{event}"
      unless !tasks.any (·.key == ("optionGroup", id)) &&
          rows.any (fun f => f.id == id && f.status == "ERROR") do
        throw (IO.userError s!"impossible event contribution reached search at {id}")
  checkSwap "apr15_0110" 1 "apr15_0150" ["64HIT","Spell","FakeGF"]
  checkSwap "apr17_0450" 0 "apr17_0470" ["64HIT","Spell","FakeGF","Baseball"]
  -- Flip the dispatch test while keeping the answer and counter fixed.
  let key := Slot.mk .f 0
  let menu := Op.menu key #[⟨1,none⟩,⟨2,none⟩]
  let fixture := fun (op : Op) =>
    let scene := Scene.mk 1 #[] (.flat #[
      ⟨1,menu⟩, ⟨2,op⟩, ⟨3,.set ⟨.f,1⟩ (.lit 1)⟩, ⟨4,.dialog key⟩])
    Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
  -- Reuse the same indexed trace after changing the VM dispatch.
  let db : Corpus := {
    traces := #[⟨.steamDefault, #[(.enter 0,1),(.choose 0,1),(.advance,2)]⟩]
    observations := #[#[.cards "test" #["src"] 1, .cards "test" #["excluded"] 3]] }
  let ex : Guide.EndingExclusion := {
    excludedTargets := #[⟨"test","excluded"⟩], reachableTargets := #[⟨"test","other"⟩] }
  let node := {(default : Guide.Node) with id := "src", endingExclusions := some #[ex]}
  let ch := {(default : Guide.Section) with sectionId := "test", nodes := #[node]}
  let mapped : Catalog := {
    nodes := .ofList [("src",node),("excluded",{node with id := "excluded"}),("other",{node with id := "other"})]
    goals := .ofList [("src",#[{cursor := ⟨1,0⟩, action := some (.choose 0)}]),
      ("excluded",#[{cursor := ⟨1,2⟩}]), ("other",#[{cursor := ⟨1,3⟩}])] }
  for k in [1,0] do
    let p := fixture (.test (.bin .eq (.read key) (.lit k)) 3)
    let some start := replay p {} [.enter 0]
      | throw (IO.userError "choice fixture failed to enter")
    for effect in [EventEffect.increment 1, .visit 1 3] do
      unless ChoiceImpact.excludesEffect p ⟨1,0⟩ 0 effect == (k == 1) &&
          observeEffect p effect start 0 == some (k == 0) do
        throw (IO.userError "choice refutation disagreed with legal VM replay")
    if ChoiceImpact.excludesEffect p ⟨1,0⟩ 0 (.visit 1 4) then
      throw (IO.userError "the next input itself is a valid visit")
    let #[task] := endingExclusionTasks p mapped ch
      | throw (IO.userError "missing ending exclusion task")
    unless task.covered db == (k == 0) &&
        !refuteEndingExclusion p mapped db "src" {ex with «when» := some (.flag 7)} ⟨1,4,0⟩ do
      throw (IO.userError "stale or conditional exclusion counterexample retired a task")
  -- A possible write on an unknown arm and a loop both need normal search.
  for op in [Op.test (.read ⟨.g,7⟩) 3, .go 1] do
    if ChoiceImpact.excludesEffect (fixture op) ⟨1,0⟩ 0 (.increment 1) then
      throw (IO.userError "uncertain choice effect was refuted")

/-- The first answer at the recruitment menu retries. Only the second
can reach the title. A generated tape is a proposal, never an exclusion. -/
private def badgeProgressTest : IO Unit := do
  let scene := 900001
  let slot : Slot := ⟨.f,0⟩
  let menu := Op.menu slot #[⟨1,none⟩,⟨2,none⟩]
  let node := fun id => {(default : Guide.Node) with id}
  let c : Catalog := {
    nodes := .ofList [("src",node "src"),("alt",node "alt"),("dst",node "dst")]
    goals := .ofList [("src",#[{cursor := ⟨scene,0⟩,action := some (.choose 1)}]),
      ("alt",#[{cursor := ⟨scene,0⟩,action := some (.choose 0)}]),
      ("dst",#[{cursor := ⟨scene,2⟩}])] }
  let check := fun (op : Op) => Id.run do
    let code := Code.flat #[⟨1,menu⟩,⟨2,.test (.read slot) 3⟩,⟨3,.nar none⟩,
      ⟨4,menu⟩,⟨5,op⟩,⟨6,.returnmenu⟩]
    let p := Program.mk [Scene.mk scene #[] code] #[⟨1,scene,.lit 1⟩] ⟨.g,0⟩ #[] #[]
    let actions := [Action.choose 1,.advance,.advance]
    let some target := replay p {} (.enter 0 :: actions) | return false
    return checkBadgeExit p c "alt" "alt" #["src"] #["dst"] ⟨.steamDefault,[.enter 0],actions,target⟩
  unless check (.test (.read slot) 3) do
    throw (IO.userError "the generated retry never reached its second option")
  for op in [Op.go 3, .go 4, .call scene 4] do
    if check op then throw (IO.userError "a cyclic alternate arm proved a badge exclusion")

/-- Nested verifier runs can launch their own workers. Isolate their streams
and join the dedicated callers before emitting output in declaration order. -/
private def runAudits (jobs : Array (IO Unit)) : IO Unit := do
  let logs ← runIndexed jobs.size (Array.range jobs.size) jobs.size fun i =>
    IO.FS.withIsolatedStreams (isolateStderr := false) jobs[i]!
  for (log, _) in logs do IO.print log

/-- Feed the changed formula to the guidance verifier itself, without
the formula family or any replay witnesses supplying a rejection. -/
private def schoolGuidanceTest (sections : Array Guide.Section) (c : Catalog)
    (table : Guide.Menus) (graph : Graph) : IO Unit := do
  let expectError := fun (owner : String) (bad : Catalog) (menus : Guide.Menus) => do
    let rows := routeGuidanceFindings program graph bad sections menus {} none (· == owner)
    unless rows.any (fun r => r.id == owner && r.status == "ERROR") do
      throw (IO.userError s!"accepted incorrect guidance for {owner}")
  let reject := fun (owner id : String) (f : Guide.ConditionFormula) => do
    let some n := c.nodes[id]? | throw (IO.userError s!"missing recap {id}")
    expectError owner {c with nodes := c.nodes.insert id {n with conditionFormula := some f}} table
  let some links := table.optionLinks | throw (IO.userError "missing event links")
  expectError "cast/spell" c {table with optionLinks := some {links with Spell := links.Storage}}
  for (owner, r) in [("cast/spell", links.Spell), ("cast/storage", links.Storage)] do
    let n := c.nodes[r.nodeId]!
    expectError owner {c with nodes := c.nodes.insert n.id {n with eventMark := some "Basketball"}} table
  let day := c.chapters["public/apr-24"]!
  let moved := (c.chapters.erase day.sectionId).insert "public/apr-25" {day with sectionId := "public/apr-25"}
  expectError "cast/spell" {c with chapters := moved} table
  let some (.any #[.observed a, .observed b]) := c.nodes["after_story_1540"]?.bind (·.conditionFormula)
    | throw (IO.userError "missing school encounter recap")
  reject "cast/story" "after_story_1540" (.any #[.observed a, .observed {b with nodeId := "nagisa_1290"}])
  let some (.all #[help,.not (.picked lunch)]) := c.nodes["apr20_0020"]?.bind (·.conditionFormula)
    | throw (IO.userError "missing drama recap")
  reject "apr16_0410" "apr20_0020" (.all #[help,.not (.picked {lunch with nodeId := "apr18_0540"})])
  let some (.all #[dates,window,.any #[.not (.picked job),reply]]) :=
      c.nodes["apr24_0490"]?.bind (·.conditionFormula) | throw (IO.userError "missing meeting recap")
  let changed := Guide.ConditionFormula.picked {job with nodeId := "apr20_0230"}
  reject "apr22_0500" "apr24_0490" (.all #[dates,window,.any #[.not changed,reply]])
  reject "apr22_0500" "apr24_0490" (.all #[dates,window,.not (.picked job)])

private def sharedMenuTest (sections : Array Guide.Section) (c : Catalog) (table : Guide.Menus) : IO Unit := do
  let graph := buildGraph program #[]
  schoolGuidanceTest sections c table graph
  let replace := fun (sc pc : Nat) (op : Op) =>
    {program with sceneTable := SceneTable.ofList (program.sceneList.map fun s =>
      if s.id != sc then s else {s with stream := .flat (s.code.modify pc fun i => {i with op})})}
  IO.ofExcept (lunchSubstitution program graph c table)
  let home := replace 419 185 (.go 139)
  if (lunchSubstitution home (buildGraph home #[]) c table).isOk then
    throw (IO.userError "library substituted for go-home answer")
  let gate := fun p catalog => RouteGuidance.EndingGuidance.baseballGate
    {p, graph, c := catalog, db := {}} table
  if let .error (_,why) := gate program c then throw (IO.userError why)
  if (gate (replace 426 228 (.go 229)) c).isOk then
    throw (IO.userError "baseball without the gunfight prerequisites")
  let some endCard := c.nodes["apr26_0260"]? | throw (IO.userError "missing solo ending")
  let bad := {c with nodes := c.nodes.insert endCard.id {endCard with endingKind := some .good}}
  if (gate program bad).isOk then throw (IO.userError "solo walk accepted a good ending")

private def storyFactsTest (c : Catalog) : IO Unit := do
  let replace := fun (sc pc : Nat) (op : Op) =>
    {program with sceneTable := SceneTable.ofList (program.sceneList.map fun s =>
      if s.id != sc then s else {s with stream := .flat (s.code.modify pc fun i => {i with op})})}
  let reject := fun (key : String) (p : Program) (cards : Catalog) => do
    let ev : RouteGuidance.Evidence := {p,graph := buildGraph p #[],c := cards,db := {}}
    let id := "story/" ++ key
    let rows := StoryFacts.findings ev none (· == id)
    unless rows.any (fun r => r.id == id && r.status == "ERROR") do
      throw (IO.userError s!"accepted false story claim: {key}")
  reject "world" (replace 6900 36 (.menu ⟨.f,1089⟩ #[⟨0,none⟩])) c
  -- Force the revisit directly into the scene after the first-visit write.
  reject "rooms" (replace 6428 255 (.go 257)) c
  reject "bread" (replace 424 8 (.go 12)) c
  let some low := c.nodes["after_story_0460"]? | throw (IO.userError "missing Akio gate")
  let some high := c.nodes["after_story_1620"]? | throw (IO.userError "missing True End gate")
  reject "orbs" program {c with nodes := c.nodes.insert low.id {low with conditionFormula := high.conditionFormula}}
  if StoryFacts.check (replace 6800 4350 (.test (.bin .gt (.read ⟨.g,0⟩) (.lit 9)) 4352)) then
    throw (IO.userError "accepted ten-orb Akio entrance")

private def annotationScopeTest (ev : RouteGuidance.Evidence) (table : Guide.Menus) : IO Unit := do
  let c := ev.c
  let some gate := c.nodes["after_story_1140"]? | throw (IO.userError "missing visit gate")
  let missingVisit := {c with nodes := c.nodes.insert gate.id {gate with requiresVisit := none}}
  let fails := fun (sectionId : Option String) =>
    (routeGuidanceFindings program ev.graph missingVisit #[] table {} sectionId (· == "annotations")).any
      (fun row => row.status == "ERROR" && row.id == "annotations")
  unless fails none && fails (some "after-story") && !fails (some "public/apr-14") do
    throw (IO.userError "missing visit prerequisite escaped its section scope")

private def menuNoteTest (ev : RouteGuidance.Evidence) (table : Guide.Menus) : IO Unit := do
  let check := fun table offered => RouteGuidance.EventCast.checkRestoration ev table ev.c.nodes["sunohara_0180"]! offered
  let offered := ev.c.nodes["sunohara_0240"]!
  if let .error (_,why) := check table offered then throw (IO.userError why)
  let spec := table.nodeAvailability["apr23_0570"]!
  let wrong := {spec with restoreCandidate := some "sunohara_0340"}
  if (check {table with nodeAvailability := table.nodeAvailability.insert "apr23_0570" wrong} offered).isOk then
    throw (IO.userError "accepted a different fake-girlfriend candidate")
  for key in ["1427:484","6428:769"] do
    let some m := table.bindings.find? (·.scriptMenuId == key) | throw (IO.userError key)
    let some alts := m.alternatePrompts | throw (IO.userError key)
    let a := alts[0]!
    let bad := if key == "1427:484" then
      {a with availability := .picked {sectionId := "fuuko", nodeId := "fuuko_0250"}}
    else {a with returnNextMenuId := alts[1]!.returnNextMenuId}
    for (arm,status) in [(a,"EVIDENCE_GAP"),(bad,"ERROR")] do
      let binding := {m with alternatePrompts := some (alts.set! 0 arm)}
      let rows := menuAvailabilityFindings program ev.c {bindings := #[binding]} {}
      unless rows.any (fun r => r.id == s!"{key}/{m.parentId}/altPrompt/0" && r.status == status) do
        throw (IO.userError s!"{key}: expected {status} for alternate prompt")

private def annotationTest (c : Catalog) (table : Guide.Menus) : IO Unit := do
  let ev : RouteGuidance.Evidence := {p := program, graph := buildGraph program #[], c, db := {}}
  menuNoteTest ev table
  annotationScopeTest ev table
  let check := RouteGuidance.Annotations.check
  if let .error (_,why) := check ev table then throw (IO.userError why)
  let reject := fun (id : String) (edit : Guide.Node → Guide.Node) => do
    let some n := c.nodes[id]? | throw (IO.userError s!"missing {id}")
    if (check {p := program, graph := ev.graph, db := {}, c := {c with nodes := c.nodes.insert id (edit n)}} table).isOk then
      throw (IO.userError s!"accepted invalid annotation at {id}")
  reject "after_story_1140" fun n => {n with requiresVisit := some "after_story_0800"}
  reject "apr21_0371" fun n => {n with repeatObservation := some "apr21_0040"}
  reject "apr14_0080" fun n => {n with sideTarget := some false}
  reject "apr20_0360" fun n => {n with eventTarget := some false}
  if (check ev {table with returnMenus := table.returnMenus.insert "apr20_0690" "0555:20"}).isOk then
    throw (IO.userError "accepted a return that skips the retry menu")
  -- Even an identity write preserves the branch result but breaks the frame.
  let k := Slot.mk .f 9
  let p := {program with sceneTable := SceneTable.ofList (program.sceneList.map fun s =>
    if s.id != 421 then s else
      {s with stream := .flat (s.code.modify 41 fun i => {i with op := .set k (.read k)})})}
  let bad : RouteGuidance.Evidence := {p, graph := buildGraph p #[], c, db := {}}
  let .error ("ERROR","possible write after the first observation") := RouteGuidance.Annotations.repeated bad |
    throw (IO.userError "missed an intervening F9 write")

/-- A destination card inside the callee blocks a later handoff only when
its guard fires. Replacing the call by a jump loses the return address. -/
private def handoffTest : IO Unit := do
  let link : Guide.Jump := {kind := .transition, target := ⟨"next","arrival"⟩}
  let node := fun id scene line => ({(default : Guide.Node) with
    id, kind := "date"
    scriptPoints := some #[{scene,line}]} : Guide.Node)
  let src := {node "exit" "seen1.ss" 1 with jumps := #[link]}
  let ch := {(default : Guide.Section) with sectionId := "prev", nodes := #[src]}
  let cue := {node "cue" "seen2.ss" 2 with
    scriptPoints := some #[{scene := "seen2.ss",line := 2,branch := some true}]}
  let dest := {(default : Guide.Section) with
    sectionId := "next"
    nodes := #[cue,node "arrival" "seen1.ss" 2]}
  let k := Slot.mk .f 1
  for (op,value,expected) in [(Op.call 2 0,0,"EVIDENCE_GAP"),(.call 2 0,1,"ERROR"),(.jump 2 0,0,"ERROR")] do
    let p := Program.mk [
      Scene.mk 1 #[] (.flat #[⟨1,op⟩,⟨2,.returnmenu⟩]),
      Scene.mk 2 #[] (.flat #[⟨1,.set k (.lit value)⟩,⟨2,.test (.read k) 2⟩,⟨3,.ret⟩])]
      #[⟨0,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
    let c ← IO.ofExcept (catalog p #[ch,dest] {})
    let status := fun cat => (jumpFindings p cat ch {} {}).map (·.status)
    unless status c == #[expected] do throw (IO.userError s!"wrong handoff verdict for {repr op}/{value}")
    if value == 1 then
      unless status {c with goals := c.goals.erase cue.id} == #["EVIDENCE_GAP"] do
        throw (IO.userError "incomplete chapter treated as a closed destination index")

def auditCorpusFreeTests (sections : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog program sections table)
  handoffTest
  sharedMenuTest sections c table
  storyFactsTest c
  annotationTest c table
  formulaRefutationTest sections c
  choiceImpactTest sections c
  localAgreementTest
  hiddenArmsTest
  replayProgressTest
  badgeProgressTest
  reversePromptTest
  menuEvidenceTest
  menuRetryThenExitTest
  menuDeclarationTest sections table
  menuLoopTest
  menuCrossCallScanTest
  menuActualScanTest
  menuVMContradictionTest
  menuArrivalTest
  menuTraceOrderTest
  persistentOrderTest
  savedExclusionTest
  completedAwardTest
  scanInputsOptimizationTest
  transferPlansIOTest
  runAudits #[scopedHistoryTest sections table, conditionRefDeletionTest sections table,
    conditionBasisFormulaConflictTest sections table, reportRoundTripTest sections table]
  IO.println "Checked the corpus-free audit negatives for local agreement, hidden arms, menu evidence, scoped history, condition deletion, and report replay."

def auditCorpusTests (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (_corpus : Option System.FilePath := none) : IO Unit := do
  -- Remove every retry from one guide occurrence, leaving its physical
  -- alias in another chapter intact. The generic loop scan still sees it.
  let missing := sections.map fun ch =>
    if ch.sectionId != "kappei" then ch else
      {ch with nodes := ch.nodes.map fun n => {n with jumps := n.jumps.filter (·.kind != .retry)}}
  let context ← IO.ofExcept (catalog program sections table)
  let route := {table with
    bindings := table.bindings.filter fun m => context.sectionsByNode[m.parentId]? == some "fuuko"
    hidden := table.hidden.filter (·.sectionId == "fuuko")}
  let routeRows := menuLoopFindings program context sections route db (some "fuuko") (scopedMenus program route true)
  unless routeRows.any (fun f => f.id == "1006:52" && f.status == "PASS") &&
      !routeRows.any (·.id == "1004:292") do
    throw (IO.userError "a historical menu imported another panel from its scene into the scoped audit")
  let rows := menuLoopFindings program context missing table db
  unless rows.any (fun f => f.id == "master/kappei_0150" && f.status == "ERROR") do
    throw (IO.userError "a shared panel covered a missing Master retry in a different chapter")
  runAudits #[menuOutcomeTest sections table db, addedClaimTest sections table db,
    incrementalGapsEquivalenceTest sections table context db]
  IO.println "Checked the corpus-backed audit negatives for menu outcomes, added claims, and incremental gaps."

end Clannad.Verify
