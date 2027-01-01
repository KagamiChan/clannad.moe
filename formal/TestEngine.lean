import Clannad.Verify.Badges
import Clannad.Verify.Menus
import Clannad.Verify.RouteGuidance
import Clannad.Verify.Planner
import Clannad.Verify.SkipCauses
import Clannad.BigStep
import Clannad.AutoDag
import Clannad.CounterLoop
import Clannad
import Clannad.Verify
import Checks.ControlFlow
import Checks.Corpus
import Checks.Compiler
import Checks.Diagnostics
import Checks.Persistent
import Checks.StructuralClosure
import Checks.GraphEvidence
import Checks.Display
import Checks.Segment
import Checks.DenseVM
import Checks.WorklistHistory
import Checks.GlobalInvariants
import Checks.Baseball
import Checks.YukineCast
import Lean.Data.Json.Elab

open Clannad Clannad.Generated
abbrev Test := Except String

private def expect (ok : Bool) (msg : String) : Test Unit := unless ok do throw msg

private def atSource (id line : Nat) : Test State := do
  let some sc := program.findScene? id | throw s!"missing scene {id}"
  let some pc := sc.code.findIdx? (·.line == line) | throw s!"missing seen{id}:{line}"
  return { cursor := some ⟨id,pc⟩ }

private def step (s : State) (a := Action.advance) : Test State :=
  (transition program s a).elim (.error s!"rejected {repr a} at {repr s.cursor}") pure

private def runToTitle (start : State) (answer := true) : Test (State × List (Cursor × Instr)) := do
  let mut s := start
  let mut actions := #[]
  while s.cursor.isSome do
    unless actions.size < 4096 do throw "unexpected cycle"
    let some ins := s.cursor.bind (program.fetch ·) | throw "fell off scene"
    let a := if ins.op matches .dialog _ then Action.answer answer else .advance
    s ← step s a
    actions := actions.push a
  let w := Witness.mk start actions.toList s
  expect (checkWitness program w) "witness replay"
  let some path := replayTrace program start actions.toList | throw "trace failed"
  return (s,path)

private def g (n : Nat) := Slot.mk .g n
private def f (n : Nat) := Slot.mk .f n

private def opMentionsSkillRegister (op : Op) : Bool :=
  op.destination == some ⟨.a,100⟩ ||
  match op with
  | .set _ e | .test e _ => (Solver.readSlots e).contains ⟨.a,100⟩
  | _ => false

private def titleTests : Test Unit := do
  let required := [1,2,3,4,5,6,9,12,13,15,30,31]
  let cleared : Store := required.map (fun i => (g i,1))
  let t := title program { regs := cleared ++ [(g 45,1),(f 29,7)] }
  expect (t.regs.read (g 1007) == 3 && t.regs.read (f 29) == 0) "title redraw and reset"
  for i in required do
    let partialTitle := title program { regs := cleared.write (g i) 0 }
    expect (partialTitle.regs.read (g 1007) == 1 &&
      (transition program partialTitle (.enter 1)).isNone) s!"After Story missing G{i}"
  expect ((← step {} (.enter 0)).cursor == some ⟨414,0⟩) "new game"
  let afterStory ← step t (.enter 1)
  expect (afterStory.cursor == some ⟨6800,0⟩) "After Story"
  expect ((title program {regs := [(g 1007,3)]}).regs.read (g 1007) == 3) "title monotonicity"
  -- Exercise both popup responses through the actual post-credits tail and title entry.
  let atClear ← atSource 6514 713
  let seed := (cleared.write (g 1007) 2).write (f 29) 7
  for yes in [false,true] do
    let (saved,_) ← runToTitle {atClear with regs := seed} yes
    expect (saved.regs.read (g 51) == (if yes then 7 else 0)) "playdata copy on confirmation"
    let entry ← step saved (.enter 1)
    let some restored := replay program entry (List.replicate 14 .advance) | throw "restore replay"
    expect (restored.regs.read (f 29) == (if yes then 7 else 0)) "After Story restore"
  let popup ← atSource 6514 721
  for b in [false,true] do
    let decided ← step popup (.answer b)
    expect (decided.regs.read (f 1140) == truth b) "dialog destination"
    expect ((← step decided).regs.read (f 1090) == truth b) "dialog result"
  let mut atomic := { (← atSource 415 367) with regs := [(g 20,7)] }
  for _ in [:3] do
    expect ((transition program atomic .interrupt).isNone) "interrupt inside atomic wraparound"
    atomic ← step atomic
  expect (atomic.regs.read (g 20) == 1) "rap counter wraparound"

private def sceneIndexTests : Test Unit := do
  let scene := fun id line => Scene.mk id #[] (.flat #[⟨line, .ret⟩])
  let p : Program := ⟨[scene 9001 11, scene 7 12, scene 9001 13], #[], f 0, #[], #[]⟩
  expect ((p.fetch ⟨9001,0⟩).map Instr.line == some 11 &&
    (p.fetch ⟨7,0⟩).map Instr.line == some 12) "first scene at each ID"
  expect ((p.fetch ⟨8,0⟩).isNone && (p.fetch ⟨9001,1⟩).isNone) "missing scene or instruction"
  let changed := {p with sceneTable := [scene 7 14]}
  expect ((changed.fetch ⟨9001,0⟩).isNone && (changed.fetch ⟨7,0⟩).map Instr.line == some 14)
    "scene replacement rebuilds the index"

private def narrationReplayTests : Test Unit := do
  let code := Code.branch 3 (.narration 3 0 0) (.branch 1
    (.flat #[⟨10,.set (g 8) (.lit 7)⟩]) (.narration 3 0 0))
  let p : Program := ⟨[Scene.mk 42 #[] code],#[⟨1,42,.lit 1⟩],g 0,#[],#[]⟩
  let start : State := {cursor := some ⟨42,1⟩}
  let stop : State := {cursor := some ⟨42,5⟩, regs := [(g 8,7)]}
  let advances := List.replicate 4 Action.advance
  expect (replay p start advances == some stop) "advance count across a narration leaf and write"
  expect ((replay p stop (List.replicate 3 .advance)).isNone) "advance past the final leaf"
  let cert : Certificate := ⟨.steamDefault,[.enter 0,.advance],advances ++ [.interrupt],title p stop⟩
  let atPC := fun pc => Observation.mk ⟨42,pc⟩ none none none 0
  expect (checkCertificate p [atPC 2,atPC 4] cert) "ordered observations inside narration leaves"
  expect (!checkCertificate p [atPC 5] cert) "interrupt counted as an observation"
  expect ((replay p {start with syscomEnabled := false} [.advance,.interrupt]).isNone)
    "interrupt in a disabled narration leaf"
  -- Returning to the title crosses one whole narration leaf without the menu,
  -- but keeps the first legal interrupt and the original step bound.
  let retry := Code.branch 5 (.narration 5 0 0) (.flat #[⟨6,.returnmenu⟩])
  let q : Program := ⟨[Scene.mk 43 #[] retry],#[⟨1,43,.lit 1⟩],g 0,#[],#[]⟩
  let atNarration : Solver.Path := {state := {cursor := some ⟨43,0⟩, syscomEnabled := false}}
  let skipped ← Verify.returnToTitle q atNarration
  expect (skipped.state.cursor.isNone && skipped.moves == [(.advance,6)])
    "disabled title return skipped one narration leaf"
  let interrupted ← Verify.returnToTitle q {atNarration with state := {atNarration.state with syscomEnabled := true}}
  expect (interrupted.state.cursor.isNone && interrupted.moves == [(.interrupt,1)])
    "enabled title return kept the first legal interrupt"
  let long := Code.branch 100001 (.narration 100001 0 0) (.flat #[⟨1,.returnmenu⟩])
  let r : Program := ⟨[Scene.mk 44 #[] long],#[⟨1,44,.lit 1⟩],g 0,#[],#[]⟩
  match Verify.returnToTitle r {state := {cursor := some ⟨44,0⟩, syscomEnabled := false}} with
  | .error _ => pure ()
  | .ok _ => throw "disabled title return crossed the step bound"

private def controlTests : Test Unit := do
  for (off,nar) in [(592,596),(612,616)] do
    let reading ← step (← atSource 9071 off)
    expect (reading.cursor == (← atSource 9071 nar).cursor && !reading.syscomEnabled &&
      (transition program reading .interrupt).isNone) "disabled narration window"
  let nar ← atSource 414 42
  expect ((← step nar .interrupt).cursor.isNone) "enabled narration interrupt"
  let menu ← atSource 414 697
  expect ((← step menu (.choose 1)).regs.read (f 1089) == 1 &&
    (transition program menu (.choose 2)).isNone && (← step menu .interrupt).cursor.isNone) "menu choices"
  expect ((transition program {menu with syscomEnabled := false} .interrupt).isNone) "disabled menu"
  let caller ← atSource 9071 599
  let called ← step caller
  expect (called.cursor == (← atSource 9071 532).cursor && called.stack.length == 1) "macro call #Z17"
  let mut s := called
  while !s.stack.isEmpty do s ← step s
  expect (s.cursor == (← atSource 9071 602).cursor) "return pc"
  let jump ← step (← atSource 414 810)
  expect (jump.cursor == some ⟨415,0⟩ && jump.stack.isEmpty) "scene jump"
  -- The Fuko skill-master macro stores a `$mes_sel` message, then calls
  -- seen9070 #Z01. Its A[100] search is presentation-only in the exported
  -- model, so the call must be automatic: no answer action is accepted, the
  -- system-menu writes still run, and RETURN reaches the caller.
  expect (program.scenes.all fun sc => sc.code.all fun ins => !opMentionsSkillRegister ins.op)
    "presentation-only Fuko skill register reached the story model"
  for (id,line) in [(1002,84),(1009,574),(1430,1810)] do
    let caller ← atSource id line
    let some entry := caller.cursor.bind (program.fetch ·) | throw s!"missing skill call at seen{id}:{line}"
    expect (entry.op matches .call 9070 _) s!"expected skill call at seen{id}:{line}"
    expect ((transition program caller (.answer true)).isNone) "skill call accepted a player answer"
    let mut called ← step caller
    expect (called.cursor == some ⟨9070,1⟩ && called.stack.length == 1) "skill call did not enter #Z01"
    called ← step called
    expect (!called.syscomEnabled) "skill entry did not disable the system menu"
    called ← step called
    expect (called.syscomEnabled) "skill return did not restore the system menu"
    called ← step called
    expect (called.cursor == caller.cursor.map (fun c => ⟨c.scene,c.pc+1⟩) &&
      called.stack.isEmpty) "skill return did not reach the caller"
  let skillEntry : State := {cursor := some ⟨9070,1⟩}
  expect ((transition program skillEntry (.answer true)).isNone &&
    (transition program skillEntry (.answer false)).isNone) "skill #Z01 still prompts"
  expect ((transition program skillEntry .advance).isSome) "skill #Z01 is not automatic"
  expect (!checkWitness program ⟨menu,[.choose 2],menu⟩) "rejected witness"

private def nameTests : Test Unit := do
  let inputs ← [1717,1724,1725,1735,1736,1767,1768,1769,1770,1771,1772].mapM (atSource 6417)
  let ids ← inputs.mapM fun s => do
    let some i := s.cursor.bind (program.fetch ·) | throw "missing name check"
    let .nameCheck r id defVal := i.op | throw s!"name instruction at {i.line}"
    expect ((← step s).regs.read r == truth defVal) "default name result"
    return id
  let mut longer := false
  let mut multiple := false
  for h : i in [:program.nameProfiles.size] do
    let mask := program.nameProfiles[i]
    let yes := fun n => mask.testBit ids[n]!
    expect (!yes 1 || (yes 3 && yes 9 && !yes 0 && !yes 2)) "full surname and given name"
    expect (!yes 2 || (yes 4 && yes 7 && !yes 0 && !yes 1)) "second full name"
    expect (!(yes 3 && yes 4) && (!yes 3 || yes 9) && (!yes 4 || yes 7)) "surname equal/contains"
    expect (!yes 0 || !(yes 7 || yes 8 || yes 9 || yes 10)) "character-set disjointness"
    longer := longer || (yes 9 && !yes 3 && !yes 1 && !yes 0)
    multiple := multiple || (yes 5 && yes 7 && yes 9 && !yes 3 && !yes 4)
    let s := { inputs[3]! with names := .custom i }
    expect ((← step s).regs.read (f 1091) == truth (yes 3)) "custom profile execution"
  expect (longer && multiple) "missing realizable custom surname"
  let yo ← atSource 2417 527
  expect ((← step yo).regs.read (f 1090) == 1) "default given name"

private def endingTests : Test Unit := do
  let start ← atSource 444 10
  let mut paths := #[]
  for (d,y1,y2,k) in [(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)] do
    let (_,path) ← runToTitle { start with regs := [(f 314,d),(f 512,y1),(f 513,y2),(f 307,k)] }
    let lines := path.map (·.2.line)
    expect (lines.contains 129 && lines.contains (if d == 0 then 14 else 20) &&
      lines.contains (if y1 != 0 || y2 != 0 then 70 else if k != 0 then 78 else 90)) "0444 branch"
    paths := paths.push lines
  expect (paths.toList.eraseDups.length == paths.size) "distinct ending traces"
  let credits ← atSource 9999 8
  for (flag,line) in [(0,77),(417,73),(820,69),(638,55)] do
    let (_,trace) ← runToTitle {credits with regs := [(f flag,1)]}
    expect (trace.any (fun (_,i) => i.line == line && (i.op matches .event (.creditArt _)))) "credits artwork"
  let (_,movie) ← runToTitle (← atSource 9081 58)
  expect (movie.any (fun (_,i) => i.line == 106 && i.op == .event .movie)) "movie"
  let ep ← atSource 6803 440
  expect ((ep.cursor.bind (program.fetch ·)).map (·.op) == some (.event .epilogue)) "epilogue"

open Lean.Json in
private def guideReloadTest : IO Unit := IO.FS.withTempDir fun dir => do
  let sectionDir := dir / "sections" / "route"
  IO.FS.createDirAll sectionDir
  let link := json% {sectionId: "route", nodeId: "event"}
  let links := mkObj (["Spell","Storage","FakeGF","Graduation","64HIT","Master"].map fun k => (k, link))
  let manifest := json% {assets: {eventMarks: $(Guide.eventMarkNames), optionLinks: $(links)}}
  IO.FS.writeFile (dir / "manifest.json") manifest.compress
  let steamState := json% {comboCurrent: 23, extra: 34, ending: 44, finalFlag: 45,
    schoolF23: 50, schoolF610: 53, schoolF831: 54, achievementCount: 123, mode: 1007, comboBest: 1010}
  for id in ["first", "edited"] do
    let chapter := json% {schemaVersion: 2, sectionId: $(id), route: "route", subgraphs: [], nodes: [], edges: []}
    let table := json% {schemaVersion: 2, nodes: {}, bindings: [], alternatePrompts: {}, menus: {
      "0001:1": {scene: "seen0001.ss", menuLine: 1, choices: [], visibility: "hidden", sectionId: $(id)}}}
    let skips := json% {causes: {}}
    let achievements := json% []
    let bindings := json% {steamState: $(steamState), slotScenes: [{scene: 414, sections: [$(id)]}], clears: [], targets: [], events: [],
      school: {requires: 0, overwriteAnswer: true, records: []}}
    IO.FS.writeFile (sectionDir / "chapter.json") chapter.compress
    IO.FS.writeFile (dir / "menus.json") table.compress
    IO.FS.writeFile (dir / "skip-causes.json") skips.compress
    IO.FS.writeFile (dir / "steam-achievements.json") achievements.compress
    IO.FS.writeFile (dir / "save-bindings.json") bindings.compress
    let (sections, menus, skipCauses, saveData) ← loadGuide dir
    unless sections.map (·.sectionId) == #[id] && menus.hidden.map (·.sectionId) == #[some id] &&
        skipCauses.causes.isEmpty && saveData.achievements.isEmpty && saveData.bindings.clears.isEmpty &&
        saveData.bindings.slotScenes == #[⟨414, #[id]⟩] do
      throw (IO.userError "guide loader did not read the current section and menu files")

  let swapped := json% {assets: {eventMarks: $(Guide.eventMarkNames.swapIfInBounds 0 1), optionLinks: $(links)}}
  IO.FS.writeFile (dir / "manifest.json") swapped.compress
  if (← (loadGuide dir).toBaseIO).isOk then
    throw (IO.userError "guide loader accepted reordered event marks")
  let missingMasterLinks := mkObj (["Spell","Storage","FakeGF","Graduation","64HIT"].map fun k => (k, link))
  let missingMaster := json% {assets: {eventMarks: $(Guide.eventMarkNames), optionLinks: $(missingMasterLinks)}}
  IO.FS.writeFile (dir / "manifest.json") missingMaster.compress
  if (← (loadGuide dir).toBaseIO).isOk then
    throw (IO.userError "guide loader accepted optionLinks missing Master")
  -- Restore valid manifest and verify manual orb endings are rejected.
  IO.FS.writeFile (dir / "manifest.json") manifest.compress
  let orbBindings := json% {steamState: $(steamState), slotScenes: [], clears: [{flag: 3, kind: "orb", endings: ["tomoyo_0950"]}], targets: [], events: [],
    school: {requires: 0, overwriteAnswer: true, records: []}}
  IO.FS.writeFile (dir / "save-bindings.json") orbBindings.compress
  if (← (loadGuide dir).toBaseIO).isOk then
    throw (IO.userError "guide loader accepted manual endings on an orb clear")

/-- Short school prologue with two distinguishable histories, followed by
the actual save decision, promotion, interrupt and restore instructions. -/
private def sessionTests : Test Unit := do
  let ops := [Op.menu (f 0) #[⟨0,none⟩,⟨1,none⟩],.nar none,
    .test (.read (f 0)) 5,.set (f 833) (.lit 1),.go 6,.set (f 826) (.lit 1)] ++
    (GlobalInvariants.schoolClearFlags.erase 1).map (fun j => Op.set (g j) (.lit 1)) ++
    [.jump 6514 340]
  let code := (ops.map fun op => Instr.mk 0 op).toArray
  let p := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == 414 then {sc with stream := .flat code} else sc}
  expect (Verify.SchoolArchive.audit p) "session fixture rejected"
  let cards : List CardSite := [0,1].map fun i =>
    {id := toString i,site := {cursor := ⟨414,0⟩,action := some (.choose i)}}
  let q : Verify.SkipBypass.Spec :=
    {menu := "",causes := {},watch := cards,targets := [],keys := [],priorKeys := []}
  for (interrupt,yes) in [(true,false),(false,false),(false,true)] do
    let mut s : State := {}
    let mut m : Choices := {}
    let mut es : Verify.FormulaEvents := {}
    let mut log : Verify.SchoolArchive.Log := {}
    let mut first := none
    for leg in [:3] do
      for tick in [:4096] do
        if tick > 0 && s.cursor.isNone then break
        if s.cursor == some ⟨6800,14⟩ then break
        let a ← match s.cursor with
        | none => pure (Action.enter (if leg == 2 then 1 else 0))
        | some c => do
          let some i := p.fetch c | throw "session fetch"
          if c.scene == 6514 && 351 ≤ c.pc && c.pc ≤ 364 then
            expect ((transition p s .interrupt).isNone && m.saved == first)
              "partial copy exposed a new history or allowed an interrupt"
            if leg == 1 then
              expect (s.regs.read (g 58) == (if c.pc ≤ 359 then 1 else 0) &&
                s.regs.read (g 63) == 0) "wrong per-slot overwrite phase"
          match i.op with
          | .menu .. => pure (.choose leg)
          | .dialog _ => pure (.answer yes)
          | .nar _ => pure (if leg == 1 && interrupt then .interrupt else .advance)
          | _ => pure .advance
        let some t := transition p s a | throw "session transition"
        log := Verify.SchoolArchive.observe p q s a m log
        es := Verify.FormulaTruth.record p cards s a m es
        m := recordChoice p m s a
        s := t
      if leg == 0 then first := m.saved
    let index := if yes then 1 else 0
    expect (s.cursor == some ⟨6800,14⟩ && m.loaded.isSome && m.loaded == m.saved &&
      ((m.loaded == first) == !yes) && (m.loaded.getD []).map Prod.snd == [index] &&
      log.loaded == [toString index] && es.loaded.picked.contains (toString index) &&
      !es.loaded.picked.contains (toString (1-index)) &&
      s.regs.read (f 826) == truth (!yes) && s.regs.read (f 833) == truth yes)
      "restored a stale history or paired it with the wrong school save"
  for j in [58,63] do
    for v in [-1,0,1,2] do
      expect (Verify.SchoolArchive.importBits [(g j,v)] == (v == 0 || v == 1))
        "incorrect imported school bit domain"

private def schoolArchiveTests (c : Verify.Catalog) (data : Guide.SaveData) : Test Unit := do
  let school := data.bindings.school
  let status := fun p spec =>
    let d := {data with bindings := {data.bindings with school := spec}}
    ((Verify.saveBindingsFindings p c d {}).filter (·.id == "school/overwrite")).map (·.status)
  -- The universal check does not replace either reachability witness.
  expect (status program school == #["EVIDENCE_GAP"]) "school archive baseline"
  expect (status program {school with overwriteAnswer := !school.overwriteAnswer} == #["ERROR"])
    "empty corpus accepted an inverted overwrite answer"
  let records := school.records.map fun r => {r with answers := r.answers.map fun a =>
    {a with flags := a.flags.map fun i => if i == 56 then 55 else i}}
  expect (status program {school with records} == #["ERROR"])
    "empty corpus accepted a missing school field"

  -- Keep every destination and the final history marker intact. A shape
  -- check alone cannot tell a copy from the wrong source on either leg.
  for (sid,pc,op) in [(6514,351,Op.set ⟨.g,51⟩ (.read ⟨.f,31⟩)),
      (6800,0,.set ⟨.f,29⟩ (.read ⟨.g,52⟩)), (6514,350,.go 351),
      (6514,359,.set (g 58) (.read (f 833))), (6514,364,.set (g 63) (.read (f 826))),
      (6428,550,.set (f 826) (.lit 2)), (6428,1327,.set (f 833) (.lit (-1))),
      (414,0,.jump 6514 359), (414,0,.call 6800 13), (414,0,.set (g 52) (.lit 1))] do
    let some sc := program.findScene? sid | throw "missing archive scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    expect (status mutant school == #["ERROR"]) s!"empty corpus accepted archive mutant {sid}:{pc}"

private def achievementCardTests (c : Verify.Catalog) (d : Guide.SaveData) : Test Unit := do
  let localRows := d.achievements.filter (Verify.AchievementCard.required ·.flag)
  let sites := localRows.flatMap fun a => Verify.sitesFor c (a.targetId.getD "")
  expect (localRows.size == 16 && sites.size == 21) "achievement card coverage changed"
  let failures := fun p catalog data =>
    ((Verify.saveBindingsFindings p catalog data {}).filter fun row =>
      row.kind == "steamAchievement" && row.status == "ERROR").map (·.id)
  expect (failures program c d == #[]) "achievement cards rejected without witnesses"
  let wrong := d.achievements.map fun a =>
    if Verify.AchievementCard.required a.flag then
      {a with targetId := some (if a.flag == 104 then "kotomi_0950" else "fuuko_1700")}
    else a
  expect (failures program c {d with achievements := wrong} ==
    localRows.map fun a => s!"{a.id}/G{a.flag}") "empty corpus accepted swapped achievement targets"

  let combo := "ACH_TOMOYO_FINAL_WEAPON/G118"
  let jet := "ACH_JET_SAITOU/G121"
  let swapped := d.achievements.map fun a =>
    if a.flag == 118 then {a with targetId := some "apr22_0870"}
    else if a.flag == 121 then {a with targetId := some "tomoyo_0520"} else a
  expect ((failures program c {d with achievements := swapped}).toList.mergeSort == [jet,combo])
    "empty corpus accepted reversed conditional achievement targets"
  let attempt := c.nodes["tomoyo_0520"]!
  let missing := {c with nodes := c.nodes.insert attempt.id {attempt with persistentPoints := none}}
  expect (failures program missing d == #[combo]) "attempt alone certified 64 HIT"
  let key := "apr22_0870"
  let opts := c.goals[key]!
  expect (opts.size == 3) "missing Jet Saitou bindings"
  for xs in [opts.pop,opts.map fun o => {o with action := some (.choose 0)}] do
    expect (failures program {c with goals := c.goals.insert key xs} d == #[jet])
      "empty corpus accepted an incomplete or reversed Jet Saitou option"

  -- A good first binding cannot excuse a spurious additional site.
  let id := "after_story_1740"
  let extra := (c.goals[id]?.getD #[]).push {cursor := ⟨6803,0⟩}
  expect (failures program {c with goals := c.goals.insert id extra} d == #["ACH_TRUE_END/G116"])
    "empty corpus accepted a premature True End observation"

  -- Keep the complete first-award block intact. A bypass or an independent
  -- clear writer would allow reaching the ending without the achievement.
  for (sc,pc,op,id) in [(4800,91,Op.go 101,"ACH_KOTOMI/G105"),
      (4800,88,.set ⟨.g,5⟩ (.lit 1),"ACH_KOTOMI/G105"),
      (6514,340,.go 346,"ACH_NAGISA/G103"),
      (9071,84,.test (.bin .le (.lit 63) (.read ⟨.f,1123⟩)) 92,combo),
      (9071,83,.go 83,combo), (2511,432,.go 435,combo),
      (422,350,.test (.bin .eq (.read ⟨.f,805⟩) (.lit 2)) 371,jet),
      (422,325,.go 360,jet), (422,271,.go 360,jet)] do
    let some scene := program.findScene? sc | throw "missing achievement scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (failures mutant c d == #[id]) s!"empty corpus accepted achievement redirect {sc}:{pc}"

private def saveMetaTests (c : Verify.Catalog) (data : Guide.SaveData) : Test Unit := do
  let status := fun p d id =>
    ((Verify.saveBindingsFindings p c d {}).filter (·.id == id)).map (·.status)
  let replayId := "replay/G43"
  let spend := "spend/G32"
  let target := "after_story_1860/G35"
  let absent := "fujibayashi_0490/realLive/G16"
  let rows := Verify.saveBindingsFindings program c data {}
  for (id,want) in [("unlock","PASS"),(absent,"PASS"),(replayId,"EVIDENCE_GAP"),
      (spend,"EVIDENCE_GAP"),(target,"EVIDENCE_GAP")] do
    expect (rows.any fun r => r.id == id && r.status == want) s!"wrong empty-corpus result for {id}"
  let clears := data.bindings.clears.map fun cl =>
    if cl.flag == 1 then {cl with unlock := none}
    else if cl.flag == 43 then {cl with endings := some #["after_story_1860"]} else cl
  let wrong := {data with bindings := {data.bindings with clears}}
  for id in ["unlock",replayId] do
    expect (status program wrong id == #["ERROR"]) s!"accepted invalid {id} declaration"
  -- Retain every positive flag conjunct but make the promotion impossible.
  let promo := program.promotions[1]!
  let disabled := {promo with guard := .bin .and promo.guard (.lit 0)}
  let blocked := {program with promotions := program.promotions.set! 1 disabled}
  expect (status blocked data "unlock" == #["ERROR"]) "accepted disabled title promotion"
  let entry := {program with entries := program.entries.set! 1 {program.entries[1]! with guard := .lit 1}}
  expect (status entry data "unlock" == #["ERROR"]) "accepted an unconditional After Story entry"
  for (id,sc,pc,op) in [
      (spend,6429,117,Op.go 118), (spend,6729,107,.go 108),
      (spend,6429,151,.set ⟨.g,0⟩ (.lit 0)), (spend,6802,2157,.go 2160),
      (spend,6802,2644,.set ⟨.g,0⟩ (.lit 1)),
      (replayId,6803,25,.test (.bin .eq (.read ⟨.g,43⟩) (.lit 1)) 26),
      (replayId,6803,26,.go 32), (replayId,6803,87,.go 88),
      (absent,414,0,.set ⟨.g,16⟩ (.lit 1)), ("gunfight_0760/realLive/G17",414,0,.dialog ⟨.g,17⟩),
      (target,6802,3677,.go 3678), ("gunfight_0760/steam",9999,57,.go 58)] do
    let some scene := program.findScene? sc | throw "missing save scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (status mutant data id == #["ERROR"]) s!"empty corpus accepted {id} mutant {sc}:{pc}"

private def saveProgressTests (c : Verify.Catalog) (data : Guide.SaveData) : Test Unit := do
  let clears := data.bindings.clears
  let achs := data.achievements
  expect (Verify.SaveProgress.checkOrbs program clears.reverse &&
    Verify.SaveProgress.checkAggregate program achs.reverse) "save totals depend on declaration order"

  -- Omit a source with no ending or unlock metadata, and duplicate a
  -- contributor without changing the number of achievement entries.
  let bad := { data with
    bindings := { data.bindings with clears := clears.filter (·.flag != 8) }
    achievements := achs.map fun a => if a.flag == 105 then {a with flag := 106} else a }
  let rejected := fun (p : Program) (d : Guide.SaveData) =>
    let rows := Verify.saveBindingsFindings p c d {}
    ["orb-conservation","aggregate-conservation"].all fun id =>
      rows.any fun row => row.id == id && row.status == "ERROR"
  expect (rejected program bad) "empty corpus hid invalid save totals"
  let partialWish := clears.map fun b =>
    if b.kind == .spend then { b with enables := some #[33] } else b
  expect (!Verify.SaveProgress.checkOrbs program partialWish) "accepted a missing wish dependency"

  -- Jump past both first-award guards without editing either write site.
  let some sc := program.findScene? 4800 | throw "missing joint award scene"
  let redirect := fun (code : Array Instr) =>
    { program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s }
  let flat := redirect sc.code
  expect (Verify.SaveProgress.checkOrbs flat clears &&
    Verify.SaveProgress.checkAggregate flat achs) "rejected unchanged flat award scene"
  expect (rejected (redirect (sc.code.set! 90 ⟨0,.go 94⟩)) data)
    "empty corpus hid a jump into both award blocks"

private def skipArmTests (book : Array Guide.Section) (c : Verify.Catalog)
    (causes : Guide.SkipCauses) : Test Unit := do
  let covered := causes.entries.filter fun (id,_) =>
    Verify.SkipCut.requiresArm (Verify.sitesFor c id).toList
  let errors := fun p catalog data =>
    (Verify.skipCausesFindings p catalog book book data {}).filter fun row =>
      row.kind == "skipCause" && row.status == "ERROR"
  expect (covered.size == 26 && (errors program c causes).isEmpty) "condition cut baseline"
  let mut goals := c.goals
  for (_,cause) in covered do
    for e in cause.entrances do
      let id := e.ref.nodeId
      let some sites := c.goals[id]? | throw "missing skip guard"
      goals := goals.insert id (sites.map fun o =>
        {o with branch := o.branch.map fun (expr,b) => (expr,!b)})
  let inverted := errors program {c with goals} causes
  expect (covered.all fun (id,_) => inverted.any (·.id == id)) "empty corpus hid inverted skip arms"

  let id := "apr19_0230"
  let some pair := causes.causes[id]? | throw "missing disjunction"
  let #[x,y] := pair.entrances | throw "expected two observed arms"
  for e in [x,y] do
    let single := {causes with causes := causes.causes.insert id {pair with entrances := #[e]}}
    expect ((errors program c single).any (·.id == id)) "accepted an incomplete disjunction"
    expect (!(Verify.skipCausesTasks program c book single {}).any fun task =>
      task.key == ("skipEntranceWitness", id ++ "/" ++ e.ref.nodeId))
      "scheduled an entrance witness after static rejection"

  -- The original test and both destinations survive. A new predecessor
  -- skips the test and jumps directly into the guarded menu.
  let some sc := program.findScene? 418 | throw "missing compound skip scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  let mutant := flat (sc.code.set! 249 {sc.code[249]! with op := .go 262})
  let some reached := replay mutant {cursor := some ⟨418,249⟩} [.advance] | throw "invalid bypass"
  expect ((errors (flat sc.code) c causes).isEmpty && reached.cursor == some ⟨418,262⟩ &&
    (errors mutant c causes).any (·.id == "apr18_0860")) "empty corpus hid a path around the test"

private def skipFlowTests (book : Array Guide.Section) (c : Verify.Catalog)
    (causes : Guide.SkipCauses) : Test Unit := do
  let rows := causes.entries.filter fun (id,_) => Verify.SkipFlow.required (Verify.sitesFor c id).toList
  let targets := rows.flatMap fun (id,_) => Verify.sitesFor c id
  let inputs := rows.flatMap fun (_,ca) => ca.entrances
  expect ((rows.size,targets.size,inputs.size) == (11,12,15)) "skip flow inventory"
  let findings := fun p catalog data => Verify.skipCausesFindings p catalog book book data {}
  let has := fun (fs : Array Verify.Finding) id status => fs.any fun r =>
    r.kind == "skipCause" && r.id == id && r.status == status
  let baseline := findings program c causes
  expect (rows.all fun (id,_) => has baseline id "EVIDENCE_GAP") "lost skip reachability witnesses"
  -- Mutate only one disjunct in each row per pass, including each of
  -- the mixed choice/observation alternatives. Retain the other inputs.
  for i in [:3] do
    let mut goals := c.goals
    let mut fewer := causes.causes
    let batch := rows.filter fun (_,ca) => i < ca.entrances.size
    for (id,ca) in batch do
      let key := ca.entrances[i]!.ref.nodeId
      let flip := c.goals[key]!.map fun o =>
        match o.action,o.branch with
        | some (.choose j),_ => {o with action := some (.choose (if j == 0 then 1 else 0))}
        | _,some (e,b) => {o with branch := some (e,!b)}
        | _,_ => {o with scope := o.scope.map fun (e,b) => (e,!b)}
      goals := goals.insert key flip
      fewer := fewer.insert id {ca with entrances := ca.entrances.eraseIdx! i}
    let inverted := findings program {c with goals} causes
    let omitted := findings program c {causes := fewer}
    for (id,_) in batch do
      expect (has inverted id "ERROR" && has omitted id "ERROR") s!"unchecked skip alternative {id}/{i}"
  -- Add a real entry per target. F838 enables the gunfight menu and
  -- the entry reset keeps F410 zero. All original witnesses survive.
  let mut scenes := program.sceneList
  let mut entries := program.entries
  for i in [:targets.size] do
    let x := targets[i]!.site.cursor
    let scene := 20000+i
    scenes := scenes ++ [⟨scene,#[],.flat #[⟨0,.set ⟨.f,838⟩ (.lit 1)⟩,⟨1,.jump x.scene x.pc⟩]⟩]
    entries := entries.push ⟨0,scene,.lit 1⟩
  let bypass := {program with entries,sceneTable := scenes}
  for i in [:targets.size] do
    let some s := replay bypass {} [.enter (program.entries.size+i),.advance,.advance]
      | throw "illegal skip bypass"
    expect (targets[i]!.matches s (.choose 0) {}) "bypass did not reach the scoped target"
  let bad := findings bypass c causes
  let tasks := Verify.skipCausesTasks bypass c book causes {}
  for (id,_) in rows do
    expect (has bad id "ERROR" && !tasks.any (·.reportKey == ("skipCause",id)))
      s!"accepted or dispatched a bypassed menu at {id}"

private def skipBypassTests (book : Array Guide.Section) (c : Verify.Catalog)
    (causes : Guide.SkipCauses) : Test Unit := do
  let findings := fun p catalog data => Verify.skipCausesFindings p catalog book book data {}
  let rejected := fun (rs : Array Verify.Finding) id =>
    rs.any fun r => r.id == id && r.status == "ERROR"
  let base := findings program c causes
  expect (base.size == 53 && base.all (·.status == "EVIDENCE_GAP"))
    "static exclusion must retain every skip witness obligation"
  let menu := "apr15_0140"
  -- Preserve a legal menu and the automatic countdown but force every
  -- answer around a retry cycle before the first common continuation.
  let some sc := program.findScene? 415 | throw "missing bypass scene"
  let redirect := fun code => {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 415 then {sc with stream := .flat code} else s}
  let loop := {program with sceneTable := program.sceneList.map fun s =>
    match s.id with
    | 415 => {s with stream := .flat ((s.code.set! 634 ⟨0,.syscom false⟩).set! 635 ⟨0,.jump 1003 31⟩)}
    | 1003 => {s with stream := .flat (s.code.set! 32 ⟨0,.go 31⟩)}
    | _ => s}
  expect (AutoDag.live loop && AutoDag.check loop AutoDag.certificate &&
    (findings loop c causes).any fun r => r.id == menu && r.status == "ERROR" &&
      r.message.startsWith "cannot certify forced rejoin")
    "a retry loop was mistaken for a forced rejoin"
  let forbidden := redirect (sc.code.set! 634 ⟨0,.go 587⟩)
  expect (rejected (findings forbidden c causes) menu) "bypass entered the forbidden menu"
  -- Map the bypass onto its entrance, and a skipped-only goal onto
  -- the very next instruction after taking its referenced menu.
  let only := "after_story_1170"
  let goals := (c.goals.insert "apr15_0130" c.goals["apr15_0120"]!).insert only
    #[{cursor := ⟨6800,4786⟩}]
  let bad := findings program {c with goals} causes
  expect (rejected bad menu && rejected bad only) "accepted overlapping skip observations"
  let row := causes.causes[menu]!
  expect (rejected (findings program c
    {causes := causes.causes.insert menu {row with explicitBypasses := some #[]}}) menu)
    "accepted a missing bypass"
  -- Jump to the skipped branch after the entrance answer, before
  -- visiting the menu. Also divert an observed entrance to the school save
  -- and force F37 after the AFTER STORY menu. All entrance cuts remain valid.
  let scenes := program.sceneList.map fun sc =>
    match sc.id with
    | 415 => {sc with stream := .flat (sc.code.set! 511 ⟨0,.go 691⟩)}
    | 6422 => {sc with stream := .flat (sc.code.set! 42 ⟨0,.jump 6514 364⟩)}
    | 6800 => {sc with stream := .flat ((sc.code.set! 4786 ⟨0,.set ⟨.f,37⟩ (.lit 1)⟩).set! 4787 ⟨0,.go 5958⟩)}
    | _ => sc
  let changed := findings {program with sceneTable := scenes} c causes
  for id in [menu,"apr22_0180"] do
    expect (changed.any fun r => r.id == id && r.status == "ERROR" &&
      r.message.startsWith "cannot certify bypass separation") s!"accepted VM bypass at {id}"
  expect (rejected changed only) "accepted a skipped-only branch after its menu"

private def skipCutTests (book : Array Guide.Section) (c : Verify.Catalog)
    (causes : Guide.SkipCauses) : Test Unit := do
  let id := "after_story_0110"
  let some cause := causes.causes[id]? | throw "missing skip declaration"
  let #[entry] := cause.entrances | throw "expected one entrance"
  let rejected := fun p data =>
    (Verify.skipCausesFindings p c book book data {}).any fun row =>
      row.kind == "skipCause" && row.id == id && row.status == "ERROR"
  let wrong := { entry with ref := {entry.ref with nodeId := "after_story_0090"} }
  let inverted := { causes with causes := causes.causes.insert id {cause with entrances := #[wrong]} }
  expect (rejected program inverted) "empty corpus hid an inverted skip entrance"
  expect (!(Verify.skipCausesTasks program c book inverted {}).any fun task =>
      task.key == ("skipEntranceWitness", id ++ "/" ++ wrong.ref.nodeId))
    "scheduled witness search for a failed static entrance"

  -- A redirect after choosing the other answer reaches the target even
  -- though the original positive witness still exists.
  let some sc := program.findScene? 6800 | throw "missing entrance scene"
  let replace := fun (code : Array Instr) =>
    { program with sceneTable := program.sceneList.map fun s =>
        if s.id == sc.id then { sc with stream := .flat code } else s }
  expect (!rejected (replace sc.code) causes) "rejected the unchanged flat dispatch"
  let mutant := replace (sc.code.set! 1725 ⟨0,.go 1757⟩)
  let some reached := replay mutant {cursor := some ⟨6800,1724⟩} [.choose 0,.advance]
    | throw "invalid entrance bypass mutant"
  expect (reached.cursor == some ⟨6800,1757⟩ && rejected mutant causes)
    "empty corpus hid a VM path around the declared entrance"

private def persistentGrantTests (c : Verify.Catalog) (book : Array Guide.Section)
    (claims : Array Verify.PersistentClaim) : Test Unit := do
  let atWrite := fun (rows : Array Verify.PersistentClaim) (w : Cursor) =>
    rows.filter (·.change.cursor == w)
  let rejected := fun p catalog rows w =>
    let selected := atWrite rows w
    selected.size == 1 &&
      (Verify.persistentFindings p catalog selected {} {}).any (·.status == "ERROR") &&
      (Verify.persistentTasks p catalog book selected {}).isEmpty
  -- Remove the F146 scope, leaving an otherwise replayable clear.
  let w : Cursor := ⟨1518,461⟩
  let #[a] := atWrite claims w | throw "missing scoped grant"
  let #[b] := a.bindings | throw "missing scoped binding"
  let wide := {c with goals := c.goals.insert b.card #[{b.site with scope := none}]}
  expect (rejected program wide (← Verify.persistentClaims program book wide) w)
    "empty corpus admitted an unscoped ending"
  let edit := fun (scene pc : Nat) (op : Op) =>
    {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != scene then sc else
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
  let bypass := edit 2511 255 (.go 436)
  let some hit := transition bypass {cursor := some ⟨2511,255⟩} .advance
    | throw "invalid score bypass"
  expect (hit.cursor == some ⟨2511,436⟩ && rejected bypass c claims ⟨2511,436⟩)
    "empty corpus hid a jump around the earlier encounter"
  expect (rejected (edit 9999 45 .returnmenu) c claims ⟨6803,87⟩)
    "a title return in a callee can no longer reach the later card"
  let dropped := edit 6803 375 (.nar none)
  let remaining ← Verify.persistentClaims dropped book c
  expect ((atWrite remaining ⟨6803,375⟩).isEmpty &&
    (Verify.persistentFindings dropped c remaining {} {}).any fun row =>
      row.status == "ERROR" && row.id == "6803/375/G45")
    "removing the True End write silently removed the verification obligation"

private def persistentAwardTests (c : Verify.Catalog) (book : Array Guide.Section) : Test Unit := do
  let claims ← Verify.persistentClaims program book c
  persistentGrantTests c book claims
  let pair := fun (rows : Array Verify.PersistentClaim) =>
    rows.filter fun a => a.change.cursor == ⟨2511,740⟩ || a.change.cursor == ⟨2511,741⟩
  let rejected := fun p catalog rows =>
    let selected := pair rows
    selected.size == 2 &&
      (Verify.persistentFindings p catalog selected {} {}).all (·.status == "ERROR") &&
      (Verify.persistentTasks p catalog book selected {}).isEmpty
  let some a := (pair claims)[0]? | throw "missing clear"
  let some b := a.bindings[0]? | throw "missing award card"
  -- A scope can agree with one sample while hiding the award on another run.
  let narrow := {b.site with scope := some (.bin .eq (.read ⟨.g,0⟩) (.lit 0),true)}
  let restricted := {c with goals := c.goals.insert b.card #[narrow]}
  expect (rejected program restricted (← Verify.persistentClaims program book restricted))
    "a sample-specific scope hid a first-clear award"

  -- Rebuild both claims from the edited VM. The local binding decoder
  -- accepts either sign, so it cannot detect this reversal on its own.
  let some sc := program.findScene? 2511 | throw "missing award scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  let valid := Verify.persistentFindings (flat sc.code) c claims {} {}
  expect (valid.all (·.status == "EVIDENCE_GAP")) "empty corpus must still require witnesses"
  -- Keep both writes and the local gate intact, but bypass it from outside.
  let bypass := flat (sc.code.set! 738 {sc.code[738]! with op := .go 740})
  expect (rejected bypass c claims) "accepted a path around the first-clear gate"
  let debit := Op.set ⟨.g,0⟩ (.bin .sub (.read ⟨.g,0⟩) (.lit 1))
  let mutant := flat (sc.code.set! 741 {sc.code[741]! with op := debit})
  expect (rejected mutant c (← Verify.persistentClaims mutant book c))
    "empty corpus admitted a gain changed to a spend"

private def comboTests (c : Verify.Catalog) (data : Guide.SaveData) : Test Unit := do
  let counter := "64HIT/counter/G1010"
  let bonus := "64HIT/bonus"
  let status := fun p d id =>
    ((Verify.saveBindingsFindings p c d {}).filter (·.id == id)).map (·.status)
  let change := fun (f : Guide.SaveCounter → Guide.SaveCounter) =>
    let events := data.bindings.events.map fun ev =>
      if ev.key == "64HIT" then {ev with counter := ev.counter.map f} else ev
    {data with bindings := {data.bindings with events}}
  expect (status program data bonus == #["EVIDENCE_GAP"]) "combo still needs sibling witnesses"
  for (id,d) in [(bonus,change fun r => {r with bonus := 7}),
      (counter,change fun r => {r with minimum := 63}),
      ("64HIT/counter/G1011",change fun r => {r with flag := 1011}),
      (bonus,change fun r => {r with recordChoice := "apr18_0100"})] do
    expect (status program d id == #["ERROR"]) s!"empty corpus accepted bad binding {id}"
  -- Keep the score source and achievement write intact. Redirect the
  -- threshold or max test, bypass a gate, or alter only a sibling.
  let inc := Op.set ComboCounter.score (.bin .add (.read ComboCounter.score) (.lit 2))
  for (id,sc,pc,op) in [
      (counter,9071,84,Op.test (.bin .le (.lit 64) (.read ComboCounter.score)) 85),
      (counter,9071,99,.test (.bin .lt (.read ComboCounter.best) (.read ComboCounter.score)) 100),
      (bonus,9071,34,inc),
      (bonus,2511,407,.test (.bin .eq (.read ⟨.f,220⟩) (.lit 1)) 431),
      (bonus,2511,274,.go 303),
      (bonus,2418,203,.call 9071 30),
      (bonus,2511,441,.call 9071 30)] do
    let some scene := program.findScene? sc | throw "missing combo scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (status mutant data id == #["ERROR"]) s!"empty corpus accepted combo mutant {sc}:{pc}"

private def routeExclusionTests (c : Verify.Catalog) : Test Unit := do
  let chapter := fun id => c.chapters[c.sectionsByNode[id]!]!
  let apr24 := chapter "apr24_0470"
  let hall := chapter "nagisa_1630"
  let apr22 := chapter "apr22_0820"
  let status := fun (rows : Array Verify.Finding) id =>
    (rows.filter (·.id == id)).map (·.status)
  let g := Solver.buildGraph program #[]
  let commit := fun p graph ch route =>
    status (Verify.commitExclusivityFindings p graph c ch {}) s!"apr24_0450:apr24_0470:{route}"
  let ending := fun p graph ch => status (Verify.endingExclusionFindings p graph c ch {})
  let nagisa := "nagisa_1630/0:nagisa_1640"
  let conditional := "apr22_0820/0:apr22_0820"
  expect (commit program g apr24 "sunohara" == #["EVIDENCE_GAP"] &&
    ending program g hall nagisa == #["EVIDENCE_GAP"] &&
    ending program g apr22 conditional == #["EVIDENCE_GAP"]) "exclusions still need positive witnesses"
  let wrong := {apr24 with nodes := apr24.nodes.map fun n =>
    if n.id == "apr24_0480" then {n with jumps := #[⟨.transition,⟨"kotomi","kotomi_0010"⟩,none⟩]} else n}
  expect (commit program g wrong "kotomi" == #["ERROR"]) "accepted the wrong committed route"
  let swapped := {hall with nodes := hall.nodes.map fun n =>
    {n with endingExclusions := n.endingExclusions.map fun xs =>
      xs.map fun ex => {ex with excludedTargets := #[⟨"nagisa","nagisa_1710"⟩]}}}
  expect (ending program g swapped nagisa == #["ERROR"]) "accepted a reachable excluded ending"
  let mutate := fun (id pc : Nat) (op : Op) => {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id != id then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
  -- Rebuild the search graph too, so stale edges cannot explain rejection.
  let redirect := mutate 424 358 (.jump 4800 104)
  expect (commit redirect (Solver.buildGraph redirect #[]) apr24 "sunohara" == #["ERROR"])
    "accepted a jump into another School Life route"
  let bypass := mutate 6430 1759 (.jump 6514 340)
  expect (ending bypass (Solver.buildGraph bypass #[]) hall nagisa == #["ERROR"])
    "accepted a jump into an excluded ending"
  let prior := mutate 422 321 (.jump 7600 3370)
  expect (ending prior (Solver.buildGraph prior #[]) apr22 conditional == #["ERROR"])
    "accepted a bypass after the required earlier choice"

private def rapTests (c : Verify.Catalog) (data : Guide.SaveData) : Test Unit := do
  let gate := c.nodes["apr14_0050"]!
  let status := fun p n => (Verify.formulaFindings p c n {}).map (·.status)
  expect (status program gate == #["EVIDENCE_GAP"] && (Verify.formulaTasks program c gate).size == 2)
    "rap gate still needs both reachability witnesses"
  let inverted := {gate with conditionFormula := some (.not (.flag 20))}
  expect (status program inverted == #["ERROR"] && (Verify.formulaTasks program c inverted).isEmpty)
    "empty corpus accepted an inverted recording gate"
  let mutate := fun (sc : Scene) pc op =>
    let code := sc.code.set! pc {sc.code[pc]! with op}
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  let some tape := program.findScene? 414 | throw "missing recording"
  let shifted := mutate tape 287 (.test (.bin .gt (.read RapCounter.slot) (.lit 1)) 330)
  expect (status shifted gate == #["ERROR"] && (Verify.formulaTasks shifted c gate).isEmpty)
    "empty corpus accepted a shifted recording threshold"

  let cycle := fun p d => (Verify.saveBindingsFindings p c d {}).filter (·.id == "counter/G20/cycle")
  let rejected := fun p d => (cycle p d).map (fun row => (row.status,row.message)) ==
    #[("ERROR","uncertified rap counter or complaint transition")]
  expect ((cycle program data).map (·.status) == #["PASS"]) "missing rap cycle"
  let clears := data.bindings.clears.map fun cl =>
    if cl.flag == 20 then {cl with complaint := cl.complaint.map fun src => {src with line := 310}} else cl
  expect (rejected program {data with bindings := {data.bindings with clears}})
    "empty corpus accepted a late complaint boundary"
  let some sc := program.findScene? 415 | throw "missing complaint"
  -- Preserve the original add, threshold and reset shape. Test an
  -- unrelated writer, a skipped increment and a redirected wrap.
  for (pc,op) in [(0,Op.set RapCounter.slot (.lit (-1))), (151,.go 185),
      (183,.test (.bin .eq (.read RapCounter.slot) (.lit 8)) 184)] do
    expect (rejected (mutate sc pc op) data) s!"empty corpus accepted rap mutant at {pc}"

private def formulaArmTests (c : Verify.Catalog) : Test Unit := do
  let rejected := fun p catalog (n : Guide.Node) =>
    (Verify.formulaFindings p catalog n {}).any (fun row => row.id == n.id &&
      row.status == "ERROR" && row.message == "formula or mapped arms disagree with the VM tests") &&
    (Verify.formulaTasks p catalog n).isEmpty
  let mut count := 0
  let mut sites := 0
  let mut arms := 0
  for (_,n) in c.nodes.toList do
    let some f := n.conditionFormula | continue
    if (Verify.formulaRefs f).isEmpty then continue
    let yes := Verify.formulaGuards c n true
    let some g := yes[0]? | throw n.id
    let replace := fun xs => {c with goals := c.goals.insert g.id xs}
    -- Count only real production failures on an empty corpus.
    expect (rejected program (replace #[]) n) s!"accepted missing arm at {n.id}"
    let xs := c.goals[g.id]!
    let flip := xs.map fun o => {o with branch := o.branch.map fun (e,b) => (e,!b)}
    let reversed := match n.conditionMatch with
      | some (.stage _) => (Verify.formulaGuards c n false)[0]?.any fun other =>
        rejected program c {n with conditionMatch := some (.stage other.id)}
      | _ => rejected program (replace flip) n
    expect (reversed && rejected program (replace (xs.push g.site)) n)
      s!"accepted reversed or duplicate arm at {n.id}"
    expect ((Verify.formulaFindings program c n {}).map (·.status) == #["EVIDENCE_GAP"] &&
      (Verify.formulaTasks program c n).size == 2) s!"lost reachability requirement at {n.id}"
    count := count + 1
    sites := sites + (Verify.sitesFor c n.id).size
    arms := arms + yes.size + (Verify.formulaGuards c n false).size
  expect ((count,sites,arms) == (41,60,105)) s!"formula arms {count}/{sites}/{arms}"
  -- Widen the parent and its sole local arm together. Agreement of the
  -- two scopes no longer justifies omitting the negative outcome.
  let id := "apr21_0560"
  let widen := fun (o : Observation) => if o.cursor == ⟨421,192⟩ then {o with scope := none} else o
  let goals := [id,"apr21_0570"].foldl (fun acc key => acc.insert key (c.goals[key]!.map widen)) c.goals
  let terms := c.conditionTests[id]!.map fun (o,e) => (widen o,e)
  let wide := {c with goals, conditionTests := c.conditionTests.insert id terms}
  expect (rejected program wide c.nodes[id]!) "accepted an unguarded one-sided formula"
  -- Redirect both a direct test and a remote predicate behind an unchanged card.
  for (id,sid,pc) in [("apr23_0500",423,226),("apr24_0731",424,8)] do
    let some sc := program.findScene? sid | throw id
    let ins := sc.code[pc]!
    let .test e dst := ins.op | throw id
    let redirect := {program with sceneTable := program.sceneList.map fun s =>
      if s.id != sid then s else
      {s with stream := .flat (sc.code.set! pc {ins with op := .test e (dst+1)})}}
    expect (rejected redirect c c.nodes[id]!) s!"accepted redirected guard at {id}"

private def formulaTruthTests (c : Verify.Catalog) : Test Unit := do
  let certified := c.nodes.toList.filter fun (_,n) =>
    n.conditionFormula.isSome && Verify.FormulaTruth.required c n
  expect (certified.length == 41) s!"unexpected history formula coverage: {certified.length}"
  let rejected := fun p (n : Guide.Node) =>
    (Verify.formulaFindings p c n {}).any fun row => row.id == n.id &&
      row.status == "ERROR" && row.message == "history formula is not certified at the VM arms"
  let wrong := fun (n : Guide.Node) f => rejected program {n with conditionFormula := some f}
  let both := c.nodes["apr18_0810"]!
  let some (.all #[.picked r,b]) := both.conditionFormula | throw both.id
  expect (wrong both (.any #[.picked r,b]) && wrong both (.all #[.picked r,b,.flag 1]) &&
    wrong both (.all #[.picked {r with nodeId := "apr15_0310"},b]))
    "accepted a disjunction, unrelated global, or swapped answer for F630/F631"
  let either := c.nodes["apr17_0140"]!
  let some (.any xs) := either.conditionFormula | throw either.id
  expect (wrong either (.all xs) && wrong either (.any xs.pop)) "lost an alternative library visit"
  let score := c.nodes["kotomi_0650"]!
  let some (.atLeast k groups) := score.conditionFormula | throw score.id
  expect (wrong score (.atLeast (k-1) groups) && wrong score (.atLeast (k+1) groups))
    "accepted a shifted group threshold without any score observations"
  let some (Guide.ConditionFormula.any #[first,_]) := groups[0]? | throw score.id
  expect (wrong score (.atLeast k (groups.push first))) "counted an alternative twice"
  let q := Verify.FormulaTruth.directQuery c score (.atLeast k groups)
  let slot := Slot.mk .f Verify.impressionCounter
  -- The extra writer maps six to seven, leaving both threshold arms unchanged.
  for (pc,delta) in [(144,Expr.lit 2),(339,.bin .eq (.read slot) (.lit 6))] do
    let op := Op.set slot (.bin .add (.read slot) delta)
    let bad := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != 4505 then sc else
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
    let g := Solver.buildGraph bad #[]
    expect (rejected bad score && !Verify.FormulaTruth.check bad g q)
      s!"accepted a wrong Impression score at 4505:{pc}"
    if pc == 339 then
      expect (Verify.FormulaTruth.check bad g {q with counter := none})
        "score-only mutant unexpectedly changed branch truth"
  let loop := c.nodes["nagisa_0390"]!
  let some (.observed visit) := loop.conditionFormula | throw loop.id
  expect (wrong loop (.not (.observed visit))) "inverted the previous visit at a repeated guard"
  -- Rebuild the graph independently too. A stale instruction comparison
  -- must not be the only reason that the wrong write or bypass fails.
  for op in [Op.set ⟨.f,630⟩ (.lit 0), .go 901] do
    let bad := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != 415 then sc else
        {sc with stream := .flat (sc.code.set! 900 {sc.code[900]! with op})}}
    let arms := Verify.FormulaTruth.armsFor c both
    let q := Verify.FormulaTruth.query c (.all #[.picked r,b]) arms
    expect (rejected bad both && !Verify.FormulaTruth.check bad (Solver.buildGraph bad #[]) q)
      "accepted a missing F630 grant"

  let april := c.nodes["apr23_0500"]!
  let some (.all cs) := april.conditionFormula | throw april.id
  expect (wrong april (.all cs.pop) && wrong april (.all (cs.set! 5 (.not cs[5]!))))
    "accepted a dropped conjunct or inverted April 20 prerequisite"
  let meeting := c.nodes["after_story_1540"]!
  let some (.any visits) := meeting.conditionFormula | throw meeting.id
  expect (wrong meeting (.any visits.pop) && wrong meeting (.any (visits.set! 0 visits[1]!)))
    "accepted an incomplete school meeting history"
  let master := c.nodes["fuuko_0820"]!
  let some (.all skills) := master.conditionFormula | throw master.id
  let some (Guide.ConditionFormula.atLeast k items) := skills[0]? | throw master.id
  -- The dispatch checker already rejects a changed checklist. Exercise
  -- the independent history proof as well, even if dispatch fails first.
  for group in [Guide.ConditionFormula.atLeast (k+1) items,.atLeast k items.pop] do
    let f := Guide.ConditionFormula.all (skills.set! 0 group)
    let rows := Verify.formulaFindings program c {master with conditionFormula := some f} {}
    expect (rows.any (·.status == "ERROR") && !Verify.FormulaTruth.certify program c master f)
      "accepted an altered skill threshold or missing training day"
  for (n,scene,pc,op) in [
      (meeting,6514,351,Op.set ⟨.g,51⟩ (.lit 0)),
      (meeting,6800,0,.set ⟨.f,29⟩ (.read ⟨.g,52⟩)),
      (meeting,6429,200,.set ⟨.f,29⟩ (.lit 0)),
      (april,420,8,.test (.bin .eq (.read ⟨.f,9⟩) (.lit 0)) 14),
      (master,1009,222,.set ⟨.f,125⟩ (.lit 0))] do
    let bad := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != scene then sc else
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
    let some f := n.conditionFormula | throw n.id
    let g := Solver.buildGraph bad #[]
    let arms := Verify.FormulaTruth.armsFor c n
    let accepted := if n.id == meeting.id then Verify.FormulaArchive.check bad g c f arms
      else Verify.FormulaTruth.parts bad g c f arms (n.id == master.id)
    expect (rejected bad n && !accepted) s!"history certificate survived {scene}:{pc}"

private def formulaDispatchTests (c : Verify.Catalog) : Test Unit := do
  let rejected := fun p (n : Guide.Node) =>
    (Verify.formulaFindings p c n {}).any (fun row => row.id == n.id && row.status == "ERROR") &&
    (Verify.formulaTasks p c n).isEmpty
  let mutate := fun (x : Cursor) (op : Op) =>
    {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != x.scene then sc else
      {sc with stream := .flat (sc.code.set! x.pc {sc.code[x.pc]! with op})}}
  let mut count := 0
  for (_,n) in c.nodes.toList do
    let parents := Verify.sitesFor c n.id
    unless n.kind == "condition" && parents.any Verify.FormulaDispatch.required do continue
    count := count + 1
    let some f := n.conditionFormula | throw n.id
    let change := fun g => rejected program {n with conditionFormula := some g}
    let shorten : Guide.ConditionFormula := match f with
      | .not (.any xs) => .not (.any xs.pop)
      | .any xs => .any xs.pop
      | .all xs => .all xs.pop
      | _ => Guide.ConditionFormula.any #[]
    expect (rejected program {n with conditionFormula := none} && change (.not f) && change shorten)
      s!"missing, reversed or incomplete formula accepted at {n.id}"
    if let Guide.ConditionFormula.all xs := f then
      let some (Guide.ConditionFormula.atLeast k opts) := xs[0]? | throw n.id
      expect (change (.all (xs.set! 0 (.atLeast (k+1) opts))) &&
        change (.all (xs.set! 0 (.atLeast k opts.pop)))) "lost a Master threshold or option"
    for z in parents do
      let x := z.site.cursor
      let some (.test _ d) := (program.fetch x).map Instr.op | throw n.id
      expect (rejected (mutate x (.test (.lit 1) d)) n) s!"accepted altered guard at {n.id}/{x.pc}"
  expect (count == 7) s!"expected seven complex formula checks, found {count}"
  let master := c.nodes["fuuko_0820"]!
  expect (rejected (mutate ⟨1430,542⟩ (.test (.lit 0) 552)) master &&
    rejected (mutate ⟨9070,2⟩ (.set ⟨.f,125⟩ (.lit 1))) master) "unchecked second test or helper"
  let recruit := c.nodes["nagisa_0980"]!
  expect (rejected (mutate ⟨6428,595⟩ (.go 1348)) recruit &&
    rejected (mutate ⟨6428,551⟩ (.go 159)) recruit) "unchecked recruitment bypass or return"

private def formulaForkTests (c : Verify.Catalog) : Test Unit := do
  let rejected := fun p n =>
    (Verify.formulaFindings p c n {}).any (·.status == "ERROR") &&
      (Verify.formulaTasks p c n).isEmpty
  let gate := c.nodes["after_story_0460"]!
  -- Both outcomes remain possible at 12. Refuting an impossible witness
  -- alone cannot detect the single disagreeing cell at 11.
  expect (rejected program {gate with conditionFormula := some (.orbs (some 12) none none)})
    "empty corpus hid a shifted light threshold"
  let wish := c.nodes["nagisa_1270"]!
  let some (.all items) := wish.conditionFormula | throw "missing wish conjunction"
  expect (rejected program {wish with conditionFormula := some (.all (items.pop))})
    "accepted a wish without the final counter guard"
  let projected := c.nodes["yukine_0581"]!
  expect (rejected program {projected with conditionFormula := some (.not (.flag 6))})
    "substituted the enclosing test for the projected predicate"

  let some sc := program.findScene? 6800 | throw "missing threshold scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  expect ((Verify.formulaTasks (flat sc.code) c gate).size == 2 &&
    (Verify.formulaFindings program c gate {}).any (·.status == "EVIDENCE_GAP"))
    "static agreement replaced the two reachability witnesses"
  let ins := sc.code[4326]!
  let .test e dst := ins.op | throw "missing light guard"
  let redirect := flat (sc.code.set! 4326 {ins with op := .test e (dst+1)})
  expect (rejected redirect gate) "empty corpus hid a changed VM branch destination"

private def menuAvailabilityTests (c : Verify.Catalog) (table : Guide.Menus) : Test Unit := do
  let rows := fun p menus => Verify.menuAvailabilityFindings p c menus {}
  let base := rows program table
  expect (base.size == 46 && base.all (·.status == "EVIDENCE_GAP"))
    "availability certificates must still require witnesses"
  let some left := table.bindings.find? (·.scriptMenuId == "5422:406") | throw "missing variant"
  let some right := table.bindings.find? (·.scriptMenuId == "5422:816") | throw "missing sibling"
  let some room := table.bindings.find? (·.scriptMenuId == "6428:769") | throw "missing room"
  let some node := table.nodeAvailability["apr24_0250"]? | throw "missing decision"
  let rejected := fun p ms =>
    let menus := {table with bindings := ms, nodeAvailability := ({} : Std.HashMap String Guide.NodeAvailability).insert "apr24_0250" node}
    let errors := (rows p menus).filter (·.status == "ERROR")
    fun id => errors.any (·.id == id)
  let overlap := rejected program #[left,{right with availability := left.availability}]
  expect (overlap "5422:816/apr22_0530" && overlap "apr22_0530")
    "empty corpus accepted a false prerequisite or simultaneous sibling match"
  let some #[a,b] := room.alternatePrompts | throw "missing return prompts"
  let alt := "6428:769/nagisa_0300/altPrompt/0"
  for bad in [{a with returnGuard := b.returnGuard},{a with promptSource := b.promptSource}] do
    expect (rejected program #[{room with alternatePrompts := some #[bad,b]}] alt)
      "empty corpus accepted a swapped return arm or source"
  for (sc,pc,op,id) in [(5422,130,Op.go 131,"5422:406/apr22_0530"),
      (6428,1174,.test (.bin .eq (.read ⟨.f,630⟩) (.lit 0)) 1344,alt),
      (6428,1341,.go 1343,alt),(424,65,.test (.lit 1) 133,"apr24_0250")] do
    let some scene := program.findScene? sc | throw "missing availability scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (rejected mutant #[left,right,room] id) s!"empty corpus accepted availability bypass {sc}:{pc}"

private def hiddenDispatchTests (c : Verify.Catalog) (table : Guide.Menus) : Test Unit := do
  let statuses := fun p menus =>
    ((Verify.menuStructureErrors p c menus).filter fun row =>
      row.kind == "hiddenMenu" && row.id == "dispatch").map (·.status)
  expect (statuses program table == #[]) "valid hidden dispatch required a witness"
  let other := table.hidden.filter fun h => h.scene != "seen7500.ss"
  expect (table.hidden.size == 16 && other.size == 6) "unexpected hidden menu inventory"
  for h in other do
    let key := h.scriptMenuId
    let missing := table.hidden.filter (·.scriptMenuId != key)
    expect (statuses program {table with hidden := missing} == #["ERROR"])
      s!"empty corpus accepted missing hidden menu {key}"
    for i in [0,1] do
      let bad := {h with choices := h.choices.set! i {h.choices[i]! with index := 1-i}}
      expect (statuses program {table with hidden := missing.push bad} == #["ERROR"])
        s!"empty corpus accepted a duplicate answer at {key}/{i}"
  -- Preserve prompt inventory. Attack the join, flag effects, gamebook
  -- caller and the path from the other F26 writer back into the prompt.
  for (sc,pc,op) in [(425,612,Op.set ⟨.f,843⟩ (.lit 0)), (425,656,.go 657),
      (4418,265,.set ⟨.f,408⟩ (.lit 1)), (4418,273,.go 242),
      (555,148,.go 146), (555,152,.returnmenu), (420,125,.call 555 0),
      (6428,1390,.go 1398), (6428,1416,.set ⟨.f,26⟩ (.lit 0)),
      (6428,1421,.jump 6429 1)] do
    let some scene := program.findScene? sc | throw "missing hidden scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (statuses mutant table == #["ERROR"]) s!"empty corpus accepted hidden mutant {sc}:{pc}"

private def quizTests (c : Verify.Catalog) (table : Guide.Menus) : Test Unit := do
  let rows := fun p catalog menus =>
    (Verify.menuStructureErrors p catalog menus).filter fun row =>
      row.kind == "hiddenMenu" && row.id == "shrinkingQuiz"
  let rejected := fun p catalog menus => (rows p catalog menus).map (·.status) == #["ERROR"]
  expect (rows program c table).isEmpty "quiz certificate needs no corpus"
  let some owner := c.nodes["misae_0020"]? | throw "missing quiz"
  let some q := owner.shrinkingQuiz | throw "missing quiz specification"
  for bad in [{q with goodEnding := q.badEnding, badEnding := q.goodEnding},
      {q with winningChoices := q.winningChoices.set! 0 q.wrongChoices[0]!},
      {q with wrongChoices := q.wrongChoices.set! 0 q.wrongChoices[1]!}] do
    let nodes := c.nodes.insert owner.id {owner with shrinkingQuiz := some bad}
    expect (rejected program {c with nodes} table) "empty corpus accepted a forged quiz binding"
  let hidden := table.hidden.filter (·.scriptMenuId != "7500:1552")
  expect (rejected program c {table with hidden}) "empty corpus accepted missing hidden prompt"
  -- A stale win bit, a diverted third question, an early award, a broken
  -- helper return and a wrong ending can all leave the menu inventory intact.
  for (sc,pc,op) in [(7500,415,Op.set ⟨.f,636⟩ (.lit 1)), (7500,560,.go 578),
      (7500,1486,.set ⟨.g,13⟩ (.lit 1)), (9600,8,.returnmenu),
      (7500,1455,.test (.bin .eq (.read ⟨.f,636⟩) (.lit 1)) 1490)] do
    let some scene := program.findScene? sc | throw "missing quiz scene"
    let code := scene.code.set! pc {scene.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc then {scene with stream := .flat code} else s}
    expect (rejected mutant c table) s!"empty corpus accepted quiz mutant {sc}:{pc}"

private def menuPartitionTests (book : Array Guide.Section) (c : Verify.Catalog)
    (table : Guide.Menus) : Test Unit := do
  let rejected := fun p catalog menus =>
    (Verify.menuStructureErrors p catalog menus).any fun row =>
      row.kind == "menuPartition" && row.status == "ERROR"
  expect (!rejected program c table) "valid menu partition required a corpus"
  -- Both retry cards now name the first round. Rebuild the catalog so that
  -- parent and option observations still agree with the faulty declaration.
  let overlap := {table with bindings := table.bindings.map fun m =>
    if m.parentId == "fuuko_1070" then
      {m with round := m.round.map fun r => {r with count := 0}}
    else m}
  expect (rejected program (← Verify.catalog program book overlap) overlap)
    "empty corpus hid overlapping retry rounds"
  -- Remove a single answer's date guard without touching its prompt.
  let id := "apr18_0600"
  let some sites := c.goals[id]? | throw "missing date-scoped answer"
  let loose := {c with goals := c.goals.insert id (sites.map fun o => {o with scope := none})}
  expect (rejected program loose table) "empty corpus hid a leaked answer"

  -- Keep arity, line, serials and every scope intact, but write the answer
  -- into the round counter. Even a rebuilt catalog cannot justify this VM.
  let some sc := program.findScene? 1503 | throw "missing retry scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  let some ins := sc.code[385]? | throw "missing retry prompt"
  let .menu _ opts := ins.op | throw "expected retry menu"
  expect (!rejected (flat sc.code) c table) "rejected unchanged menu bytecode"
  let mutant := flat (sc.code.set! 385 {ins with op := .menu ⟨.f,800⟩ opts})
  expect (rejected mutant (← Verify.catalog mutant book table) table)
    "empty corpus hid a changed menu destination"

private def endingBindingTests (c : Verify.Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  let cards := (book.flatMap (·.nodes)).filter (·.presentation.isSome)
  let errors := fun p catalog sections =>
    (Verify.routeGuidanceFindings p default catalog sections table {} none
      (fun id => cards.any (·.id == id))).filter fun row =>
        row.kind == "endingPresentation" && row.status == "ERROR"
  expect (cards.size == 9 && (errors program c book).isEmpty) "common ending baseline"
  -- Keep the physical return, but admit every presentation at every card.
  let loose := cards.foldl (init := c.goals) fun goals n =>
    goals.insert n.id #[⟨⟨444,76⟩,some .advance,none,none,0⟩]
  let rejected := errors program {c with goals := loose} book
  expect (cards.all fun n => rejected.any (·.id == n.id)) "empty corpus hid a missing ending gate"

  let stripped := book.map fun ch =>
    {ch with nodes := ch.nodes.map fun n => {n with presentation := none}}
  let missing := errors program (← Verify.catalog program stripped table) stripped
  expect (cards.all fun n => missing.any (·.id == n.id)) "empty corpus hid missing presentation keys"

  -- Use a genuine source cue from a different presentation.
  let id := "kappei_0250"
  let cue : Guide.SourcePoint := {scene := "seen0444.ss", line := 78, serial := some "90740"}
  let wrong := book.map fun ch => {ch with edges := ch.edges.map fun e =>
    if e.to == id then {e with endingWitness := some cue} else e}
  expect ((errors program c wrong).any (·.id == id)) "empty corpus hid a swapped monologue"

  let some sc := program.findScene? 444 | throw "missing ending scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  expect (errors (flat sc.code) c book).isEmpty "rejected identical flat ending"
  -- Overwrite a chapter flag after presentation decisions. The visible
  -- templates and the five rendering flags are unchanged.
  let overwrite := flat (sc.code.set! 73 {sc.code[73]! with op := .set ⟨.f,838⟩ (.lit 0)})
  expect ((errors overwrite (← Verify.catalog overwrite book table) book).any
    (·.id == "gunfight_0470")) "empty corpus hid a clobbered chapter guard"
  let loop := flat (sc.code.set! 76 {sc.code[76]! with op := .go 0})
  expect ((errors loop c book).size == cards.size) "empty corpus hid a missing title return"

private def graduationTests (c : Verify.Catalog) (book : Array Guide.Section) : Test Unit := do
  let rows := fun p catalog (chapters : Array Guide.Section) =>
    (chapters.flatMap (Verify.optionGroupFindings p catalog · {})).filter fun row =>
      row.kind == "optionGroup" && row.id.endsWith ":Graduation"
  let baseline := rows program c book
  expect (baseline.size == 18 && baseline.all (·.status == "EVIDENCE_GAP"))
    "graduation still needs contribution witnesses"
  let id := "apr22_0180"
  let some ch := c.sectionsByNode[id]?.bind (c.chapters[·]?) | throw "missing guest chapter"
  let fails := fun p catalog =>
    (rows p catalog #[ch]).any fun row => row.id == id ++ "/0:Graduation" && row.status == "ERROR"
  let some sites := c.goals["after_story_1500"]? | throw "missing Misae observations"
  let missing := {c with goals := c.goals.insert "after_story_1500" (sites.take 1)}
  expect (fails program missing) "empty corpus hid a lost solo invitation"
  let edit := fun (pc : Nat) (op : Op) => {program with
    sceneTable := program.sceneList.map fun sc =>
      if sc.id != 6800 then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
  let some ⟨_,.test e _⟩ := program.fetch ⟨6800,7370⟩ | throw "missing Tomoyo test"
  expect (!fails (edit 7370 (.test e 7372)) c && fails (edit 7370 (.test e 7371)) c)
    "empty corpus hid a bypassed Tomoyo guard"
  expect (fails (edit 8 (.set ⟨.f,826⟩ (.lit 2))) c)
    "accepted a nonbinary guest flag outside the ceremony"
  expect (fails (edit 7494 (.go 7494)) c) "accepted a loop after joint attendance"

private def routeEntryTests (c : Verify.Catalog) (book : Array Guide.Section) : Test Unit := do
  let rows := fun p catalog (chapters : Array Guide.Section) =>
    let g := Solver.buildGraph p #[]
    chapters.flatMap fun ch => Verify.badgeFindings ch {} (some (p, g, catalog))
  let entries := (rows program c book).filter fun row => (row.id.splitOn ":enter:").length > 1
  expect (entries.size == 162 && entries.all (·.status == "EVIDENCE_GAP"))
    "static route checks must retain the independent replay obligation"
  let id := "apr18_0400"
  let ch := c.chapters[c.sectionsByNode[id]!]!
  let error := fun p catalog chapter (src : String) => (rows p catalog #[chapter]).any fun row =>
    row.id == s!"{src}:enter:kotomi" && row.status == "ERROR"
  -- Move the enter badge to the exit answer without creating a duplicate.
  let flipped := {ch with nodes := ch.nodes.map fun n =>
    if n.id == id then {n with routeBadges := #[]}
    else if n.id == "apr18_0410" then {n with routeBadges := #[⟨"right","enter","kotomi"⟩]}
    else n}
  expect (error program c flipped "apr18_0410") "empty corpus accepted a route-excluding answer"
  let missing := {c with goals := c.goals.erase "kotomi_0950"}
  expect ((rows program missing #[ch]).any fun row =>
      row.id == s!"{id}:enter:kotomi" && row.status == "EVIDENCE_GAP")
    "missing route target mapping must remain an evidence gap"
  let pos := c.goals[id]![0]!.cursor
  let broken := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id != pos.scene then sc else
    {sc with stream := .flat (sc.code.set! (pos.pc+1) ⟨0,.returnmenu⟩)}}
  expect (error broken c ch id) "route evidence crossed a return to title"

private def eventGrantTests (c : Verify.Catalog) : Test Unit := do
  let rejected := fun (p : Program) (catalog : Verify.Catalog) (node key : String) => Id.run do
    let some ch := catalog.sectionsByNode[node]?.bind (catalog.chapters[·]?) | return false
    return (Verify.optionGroupFindings p catalog ch {}).any (fun r =>
      r.kind == "optionGroup" && r.id == key && r.status == "ERROR") &&
      !(Verify.optionGroupTasks p catalog ch).any (·.key == ("optionGroup",key))
  let edit := fun (scene pc : Nat) (op : Op) => {program with
    sceneTable := program.sceneList.map fun sc =>
      if sc.id != scene then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
  let id := "kotomi_0020"
  let key := id ++ "/0:Impression"
  let some #[site] := c.goals["kotomi_0030"]? | throw "missing impression option"
  let swap := {c with goals := c.goals.insert "kotomi_0030" #[{site with action := some (.choose 1)}]}
  expect (rejected program swap id key) "empty corpus hid the wrong impression answer"
  -- A constant one agrees with the true increment on a fresh counter.
  let k : Slot := ⟨.f,416⟩
  let same := edit 4420 353 (.set k (.bin .add (.read k) (.lit 1)))
  expect (!rejected same c id key && rejected (edit 4420 353 (.set k (.lit 1))) c id key)
    "accepted a sample-specific replacement for an increment"
  -- The name-dependent route must set the flag after entering the callee.
  expect (rejected (edit 5418 139 (.set ⟨.f,500⟩ (.lit 0))) c "apr18_0550" "apr18_0550/0:64HIT")
    "accepted a lost event flag in a callee"
  expect (rejected (edit 2418 57 (.go 81)) c "apr18_0050" "apr18_0050/0:Spell")
    "accepted a return before the required visit"
  expect (rejected (edit 423 707 (.set ⟨.f,17⟩ (.lit 0))) c "apr23_1100" "apr23_1100/1:Baseball")
    "accepted a lockout without the sibling grant"
  -- Keep the original grant intact. Duplicate it on the other arm,
  -- then again in the caller after the non-granting answer returns.
  let inc := Op.set k (.bin .add (.read k) (.lit 1))
  for (scene,pc) in [(4420,355),(420,25)] do
    let both := edit scene pc inc
    expect (Verify.ChoiceImpact.checkGrant both ⟨4420,259⟩ 0 (.increment 416) true &&
      rejected both c id key) "accepted a duplicate Impression gain"
  expect (rejected (edit 2418 59 (.go 175)) c "apr18_0050" "apr18_0050/0:Spell")
    "accepted a visit on both arms"
  expect (rejected (edit 423 486 (.set ⟨.f,17⟩ (.lit 1))) c "apr23_1100" "apr23_1100/1:Baseball")
    "accepted a lockout on the avoidance arm"
  expect (Verify.ChoiceImpact.invitation program ⟨6444,319⟩ &&
    !Verify.ChoiceImpact.invitation (edit 6444 320 (.go 321)) ⟨6444,319⟩)
    "accepted an invitation that skipped the Kouko scene"

open Clannad.Verify.PlannerTarget in
private def awardPolicyTests : Test Unit := do
  let cleared : State := {regs := [(⟨.g,15⟩,1)]}
  expect (!Policy.admitted .combo {} && Policy.admitted .combo cleared)
    "combo policy lost its prior-clear boundary"
  for a in [Award.master,.jet,.combo] do
    let title := if a == .combo then cleared else {}
    expect (Policy.admitted a title && Policy.check program a (Policy.answer a))
      s!"no winning policy for {repr a}"
    expect (!Policy.admitted a {title with regs := title.regs.write ⟨.g,a.flag⟩ 1})
      "already granted award counted as a fresh unlock"
  expect (!Policy.check program .jet (fun c => if c == ⟨422,322⟩ then 0 else Policy.answer .jet c))
    "declining Jet still certified a grant"
  expect (!Policy.check program .jet (Policy.answer .jet) [⟨(⟨5422,15⟩,1),[some (.lit 0,true)]⟩])
    "an out-of-scope answer discharged a mandatory route choice"

private def skillPanelTests (c : Verify.Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  let some chapter := book.find? (·.sectionId == "fuuko") | throw "missing skill chapter"
  let status := fun p catalog =>
    ((Verify.MenuContinuations.findings p catalog #[chapter] table {} {} {}).filter
      (·.id == "skills/fuuko_0850")).map (·.status)
  expect (status program c == #["EVIDENCE_GAP"]) "skill panels still require replay"
  let some n := c.nodes["fuuko_0510"]? | throw "missing failed prank"
  let wrong := {c with nodes := c.nodes.insert n.id {n with jumps := #[]}}
  expect (status program wrong == #["ERROR"]) "empty corpus hid missing failure retry"
  let some arm := c.nodes["fuuko_0640"]? | throw "missing final gate"
  let swap := {arm with choiceRef := some ⟨"fuuko","fuuko_0480"⟩}
  expect (status program {c with nodes := c.nodes.insert arm.id swap} == #["ERROR"])
    "empty corpus accepted the opposite historical pick"
  -- Preserve instruction coordinates and declarations, including the
  -- unbound fifth answer on the first five-option panel.
  for (scene,pc,op) in [
      -- Outside any panel segment, just before the first call.
      (1421,62,Op.set ⟨.f,100⟩ (.lit 1)),
      (1001,16,Op.set ⟨.f,100⟩ (.lit 2)), (1002,74,.set ⟨.f,101⟩ (.lit 0)),
      (1004,402,.set ⟨.f,103⟩ (.lit 1)), (1008,104,.set ⟨.f,104⟩ (.lit 1)),
      (1005,424,.set ⟨.f,124⟩ (.lit 1)), (1009,222,.set ⟨.f,125⟩ (.lit 0)),
      (1003,92,.event (.background 4103820149)), (1006,156,.nar none),
      (1009,62,.nar none), (1009,162,.event (.background 883682272)),
      (1006,0,.go 9), (1009,4,.ret), (1009,59,.go 12), (1006,205,.ret),
      (1006,222,.go 10), (5418,283,.set ⟨.f,502⟩ (.lit 0))] do
    let mutant := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != scene then sc else
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
    expect (status mutant c == #["ERROR"]) s!"empty corpus accepted skill mutation {scene}:{pc}"

private def continuationTests (c : Verify.Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  let mut parents : Std.HashMap String Cursor := {}
  for m in table.bindings do
    let pos ← Verify.atLine program (← Verify.sceneId m.scene) m.menuLine
    parents := parents.insert m.parentId pos
  let rows := fun p menus => Verify.MenuContinuations.findings p c book table {} menus {}
  let has := fun (rs : Array Verify.Finding) id status =>
    rs.any fun r => r.id == id && r.kind == "menuLoop" && r.status == status
  let base := rows program parents
  let search := "search/nagisa_0300"
  let skill := "master/apr23_1040"
  -- Leave each declaration intact and change only one instruction.
  for (id,scene,pc,op) in [
      ("reduced/apr18_0420",4418,240,Op.go 242),
      ("reduced/apr18_0420",4418,244,Op.go 242),
      ("reduced/gunfight_0180",425,613,.go 638),
      ("return/sunohara_0160",7400,125,.go 576),
      ("return/sunohara_0590",7400,602,.go 576),
      (search,6428,256,.set ⟨.f,823⟩ (.lit 1)),
      (search,6428,160,.go 249),
      (search,6428,902,.go 249),
      (search,6428,902,.go 903),
      (skill,1003,35,.ret),
      (skill,1003,70,.set ⟨.f,100⟩ (.lit 2))] do
    let mutant := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != scene then sc else
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
    expect (has base id "EVIDENCE_GAP" && has (rows mutant parents) id "ERROR")
      s!"{id}: missing static rejection at {scene}:{pc}"
  let swapped := parents.insert "nagisa_0340" ⟨6428,251⟩
  expect (has (rows program swapped) search "ERROR") "empty corpus hid the wrong retry submenu"
  let wrong := parents.insert "sunohara_0030" ⟨7400,576⟩
  expect (has (rows program wrong) "return/sunohara_0610" "ERROR") "accepted the wrong return menu"

private def endingReturnTests (c : Verify.Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  let cards := (book.flatMap (·.nodes)).filter fun n => n.endingKind.isSome && n.presentation.isNone
  let wanted := fun id => cards.any (·.id == id)
  let errors := fun p catalog sections =>
    (Verify.routeGuidanceFindings p default catalog sections table {} none wanted).filter fun row =>
      row.kind == "endingReturn" && row.status == "ERROR"
  let cues := (book.flatMap (·.edges)).filter fun e => wanted e.to && e.endingWitness.isSome
  expect (cards.size == 40 && (cards.flatMap (Verify.sitesFor c ·.id)).size == 46 &&
    cues.size == 29 && (errors program c book).isEmpty) "ending return baseline"

  let stripped := book.map fun ch => {ch with nodes := ch.nodes.map fun n =>
    if (wanted n.id) then {n with scriptPoints := none} else n}
  let missing := errors program (← Verify.catalog program stripped table) stripped
  expect (cards.all fun n => missing.any (·.id == n.id)) "empty corpus hid missing ending points"

  -- A valid cue that returns to title but cannot reach the other card.
  let some e := cues.find? (·.to == "nagisa_1990") | throw "missing ending cue"
  let swapped := book.map fun ch => {ch with edges := ch.edges.map fun edge =>
    if edge.to == "nagisa_2000" then {edge with endingWitness := e.endingWitness} else edge}
  expect ((errors program c swapped).map (·.id) == #["nagisa_2000"]) "accepted disconnected cue"

  let some sc := program.findScene? 6514 | throw "missing save dialog scene"
  let flat := fun (code : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {sc with stream := .flat code} else s}
  expect (errors (flat sc.code) c book).isEmpty "rejected equivalent save dialog"
  -- One arm after the dialog loops. Also run against itself to exercise
  -- the termination proof independently of the source equality check.
  let loop := flat (sc.code.set! 368 {sc.code[368]! with op := .go 368})
  expect ((errors loop c book).map (·.id) == #["nagisa_2010"] &&
    !Ending.checkReturns loop loop #[⟨6514,340⟩] #[]) "accepted looping save branch"

private def menuOutcomeTests (table : Guide.Menus) : Test Unit := do
  let rows := fun p menus => Verify.menuOutcomeFindings p menus {} #[]
  let baseline := rows program table
  expect (baseline.size == 16 && baseline.all (·.status == "EVIDENCE_GAP"))
    "static menu outcomes must still require reachability witnesses"
  -- Try all three wrong kinds on every declared option, without locale clues.
  let kinds := ["retry","conditional-retry","exit","advance"]
  for i in [:3] do
    let changed := {table with bindings := table.bindings.map fun m =>
      {m with choices := m.choices.map fun c => {c with outcome := c.outcome.map fun o =>
        {o with kind := (kinds.erase o.kind)[i]!}}}}
    let results := rows program changed
    for row in baseline do
      expect (results.any fun r => r.id == row.id && r.status == "ERROR")
        s!"accepted wrong outcome {row.id} (alternative {i})"

  -- Redirect a retry to each terminal shape, insert shared work before
  -- a return, erase shared work, collapse both sides of a conditional,
  -- and invalidate each of the two global entry assumptions.
  for (id,sid,pc,op) in [
      ("1006:52/17001040",1006,205,Op.go 222),
      ("1009:54/17001040",1009,122,.go 219),
      ("1008:21/04015080",1008,124,.set ⟨.f,123⟩ (.lit 1)),
      ("1009:54/04016300",1009,219,.ret),
      ("1006:52/17001020",1006,14,.test (.lit 0) 17),
      ("1008:21/17001050",1008,66,.test (.lit 1) 74),
      ("6428:769/18071070",6428,900,.test (.lit 0) 903),
      ("6428:769/18071070",6428,159,.go 249),
      ("1006:52/04013310",1426,688,.jump 1006 0)] do
    let some sc := program.findScene? sid | throw id
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let code := if sid == 1008 && pc == 124 then code.push ⟨0,.ret⟩ else code
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    expect ((rows mutant table).any fun r =>
      r.id == id && r.status == "ERROR" && r.message.startsWith "uncertified")
      s!"accepted menu outcome mutation {id} at {sid}:{pc}"

private def castDispatchTests (c : Verify.Catalog) (table : Guide.Menus) : Test Unit := do
  let graph := Solver.buildGraph program #[]
  let rows := fun p catalog id =>
    Verify.RouteGuidance.EventCast.findings {p, graph, c := catalog, db := {}} table none (· == id)
  for (id,site) in [("cast/storage",Cursor.mk 5424 490),("cast/spell",⟨5423,208⟩)] do
    expect ((rows program c id).map (·.status) == #["EVIDENCE_GAP"]) s!"{id} needs replay"
    -- Leave the correct site in place so the existential source check still passes.
    let some (key,goals) := c.goals.toList.find? (fun (_,xs) => xs.any (·.cursor == site))
      | throw "missing cast target"
    let extra := {goals[0]! with cursor := {site with pc := site.pc+1}}
    let bad := {c with goals := c.goals.insert key (goals.push extra)}
    let #[row] := rows program bad id | throw id
    expect (row.status == "ERROR" && row.message.startsWith "expected one physical binding") s!"ambiguous {id}"

  -- Exercise each nomination, a clobbered future guard, both recovery arms
  -- collapsing to the same menu, and a nonbinary writer in another scene.
  for (id,sid,pc,op,msg) in [
      ("cast/storage",5424,172,Op.test (CastDispatch.flagTest 507) 325,"uncertified cast"),
      ("cast/storage",5424,684,.set ⟨.f,306⟩ (.lit 1),"uncertified cast"),
      ("cast/storage",5424,466,.go 491,"uncertified cast"),
      ("cast/storage",5423,338,.set ⟨.f,508⟩ (.lit 2),"nonbinary storage"),
      ("cast/spell",5423,188,.test (CastDispatch.flagTest 209) 210,"uncertified cast"),
      ("cast/spell",7400,226,.go 227,"uncertified recovery"),
      ("cast/spell",2422,192,.set ⟨.f,214⟩ (.lit 2),"nonbinary spell")] do
    let some sc := program.findScene? sid | throw "missing cast scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    let #[row] := rows mutant c id | throw id
    expect (row.status == "ERROR" && row.message.startsWith msg)
      s!"{id} mutant {sid}:{pc} returned {row.status} {row.message}"

private def guidanceDispatchTests (c : Verify.Catalog) (sections : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  let graph := Solver.buildGraph program #[]
  let rows := fun p catalog id =>
    Verify.routeGuidanceFindings p graph catalog sections table {} none (· == id)
  let entry := "apr20_0270"
  let confession := "endings/confession"
  let cat := "endings/cat"
  let hall := "endings/hallway"
  for id in [entry,confession,cat,hall] do
    let #[row] := rows program c id | throw id
    expect (row.status == "EVIDENCE_GAP") s!"{id} still needs replay: {row.message}"
  -- Change one physical answer or target, keeping the rest of the guide intact.
  for (id,key) in [(entry,"apr21_0640"),(entry,"misae_0010"),(confession,"fujibayashi_0530"),
      (confession,"fujibayashi_0641"),(cat,"apr20_0230"),(cat,"apr20_0270"),
      (hall,"apr26_0150"),(hall,"fuuko_1870")] do
    let some sites := c.goals[key]? | throw key
    let some o := sites[0]? | throw key
    let changed := match o.action with
      | some (.choose i) => {o with action := some (.choose (1-i))}
      | _ => {o with cursor := {o.cursor with pc := o.cursor.pc+1}}
    let bad := {c with goals := c.goals.insert key (sites.set! 0 changed)}
    expect ((rows program bad id).map (·.status) == #["ERROR"]) s!"accepted {id} binding {key}"
  for (id,sid,pc,op) in [
      (entry,421,201,Op.jump 7500 294), (entry,421,217,.jump 422 0),
      (entry,421,210,.go 213), (confession,3513,554,.test (.lit 1) 594),
      (cat,420,51,.test (.lit 0) 54), (cat,7100,110,.go 111),
      (hall,6425,798,.jump 6426 1), (hall,6426,217,.go 218),
      (hall,1517,74,.test (.lit 1) 76)] do
    let some sc := program.findScene? sid | throw id
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    let #[row] := rows mutant c id | throw id
    expect (row.status == "ERROR" && row.message.startsWith "automatic dispatch failed")
      s!"{id} mutant {sid}:{pc} returned {row.status} {row.message}"

open Clannad.Verify.Planner in
private def deadlineTests (cat : Verify.Catalog) (book : Array Guide.Section) : Test Unit := do
  -- Give the planner a valid cut even for the bypass mutants. Only the
  -- independent VM check can contradict it with an empty corpus.
  let root := "apr16_0420"
  let misses := #["apr18_0570","apr18_0590","apr19_0240","apr19_0250","apr19_0310"]
  let node := fun (id : String) (dst : Array String) (pick : Option (String × String)) =>
    (id, {(default : Node) with id, edges := dst.map fun d => {(default : Edge) with to := d}, pick})
  let nodes : Nodes := Std.HashMap.ofList ([
    node root misses (some ("apr16_0410",root)),
    node "apr18_0580" #["apr18_0590","apr18_0600"] none,
    node "apr18_0600" #[] (some ("apr18_0580","apr18_0600")),
    node "apr19_0300" #["apr19_0310","apr19_0320"] none,
    node "apr19_0320" #[] (some ("apr19_0300","apr19_0320")),
    node "yukine_0620" #[] none] ++ misses.toList.map fun id => node id #[] none)
  let rows := fun p b => deadlineFindings p cat b nodes {} root
  let library := "deadline/apr15_0050/0:apr15_0060:kotomi"
  let later := "deadline/apr18_0550/0:apr18_0560:yukine"
  let early := "deadline/apr18_0550/1:apr18_0560:yukine"
  let last := "deadline/apr19_0230/0:apr19_0260:yukine"
  let baseline := rows program book
  let broken := book.map fun ch => {ch with nodes := ch.nodes.map fun n =>
    {n with routeDeadlines := n.routeDeadlines.map fun ds => ds.map fun d =>
      if d.kind == "lastChance" then {d with «when» := none}
      else {d with laterMenu := none}}}
  let rejected := fun (rs : Results) (key : String) => rs[key]?.any fun r =>
    r.status == "ERROR" && r.message.startsWith "uncertified VM"
  let invalid := rows program broken
  for key in [library,later,early,last] do
    expect (baseline[key]?.any fun r => if key == early || key == last then
      r.status == "EVIDENCE_GAP" else r.message.startsWith "expected later entry path") s!"deadline baseline {key}"
    expect (rejected invalid key) s!"missing deadline context or later menu {key}"
  for (sid,pc,op,keys) in [
      (415,265,Op.jump 4800 104,[library]), (415,424,.jump 4800 104,[library]),
      (418,224,.jump 5430 2670,[later,early]), (419,125,.jump 5430 2670,[last]),
      (5418,142,.jump 5430 2670,[later,early,last])] do
    let some sc := program.findScene? sid | throw "missing deadline scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    let result := rows mutant book
    for key in keys do
      expect (rejected result key) s!"deadline bypass {sid}:{pc} {key}"

open Clannad.Verify.Planner in
private def plannerTargetTests (cat : Verify.Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) : Test Unit := do
  -- No exported graph or corpus is needed. Use a minimal route whose
  -- required save is missing, so replay cannot detect these faults.
  let prep := preparePure program cat book table {}
  let nodes := prep.picks.toArray.map fun (id,pick) => {(default : Node) with id, pick := some pick}
  let hist := fun (id : String) (required : Bool) =>
    let (key,value) := prep.picks[id]!
    Gate.mk "history" (some key) (some (if required then #[some value] else #[some value,none])) none none none none
  let clear := fun flag => Gate.mk "clear" none none none (some flag) (some true) none
  let combo := "tomoyo_0520"
  let required := #["tomoyo_0400","apr18_0350","apr17_0550","apr18_0560","apr15_0270","tomoyo_0080"]
  let route := #[clear 15] ++ required.map (hist · true)
  let rows := fun (p : Program) gates flag =>
    let target : Target := {id := combo,kind := "event",eventKey := some "64HIT",routes := some #[gates]}
    let graph : Export := {(default : Export) with nodes,targets := #[target],events := #[⟨"64HIT",combo,flag⟩]}
    evaluatePure {prep with program := p} graph (.target (some combo))
  let verdict := fun rs status => rs == #["event/","target/"].map fun k => (k ++ combo,status)
  let check := fun p gates flag status =>
    verdict ((rows p gates flag).map fun r => (r.id,r.status)) status
  expect (check program route 23 "EVIDENCE_GAP") "combo requires a checked title save"
  expect (check program (route.set! 0 (clear 14)) 23 "ERROR" &&
    check program (route.push (clear 14)) 23 "ERROR" && check program route.pop 23 "ERROR" &&
    check program route 22 "ERROR") "accepted wrong clear, missing group or swapped unlock flag"
  for (pc,op) in [(407,Op.test (.lit 1) 431),(435,.go 436),(436,.set ⟨.g,23⟩ (.lit 0))] do
    let some sc := program.findScene? 2511 | throw "missing combo scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sc.id then {s with stream := .flat code} else s}
    expect (check mutant route 23 "ERROR") s!"accepted combo bypass at {pc}"
  let jet : Target := {id := "apr22_0870",kind := "achievement",flag := some 121}
  let some (.choices groups none pair (some bans)) := cat.nodes[jet.id]?.bind (·.targetRule)
    | throw "missing Jet rule"
  let pos := #["apr16_0210","apr17_0130","apr22_0520","apr21_0200","apr17_0070"].map (hist · true)
  -- The exported exclusions also permit a visit with the other answer.
  -- Demanding all three menus be skipped is a stronger, invalid route.
  let optional := #["apr17_0090","apr22_0610","apr21_0060"].map (hist · false)
  let path := pos ++ optional
  let cfg := Solver.buildGraph program #[]
  let index := Std.HashMap.ofList (nodes.toList.map fun n => (n.id,n))
  let valid := fun gs xorIds excludes gates =>
    staticTarget prep cfg index jet #[gates] (.choices gs none xorIds (some excludes)) 121 none
  expect (!valid groups pair bans (pos ++ optional.map fun g => {g with accepts := some #[none]}))
    "Jet certified a policy that visits a forbidden menu"
  expect (valid groups pair bans path && !valid groups pair bans.pop path &&
    !valid groups pair bans path.pop && !valid groups none bans path &&
    !valid groups.pop pair bans path) "Jet exclusion, exact-one or required group drift"

private def promptAnchorTests (table : Guide.Menus) : Test Unit := do
  let rows := Verify.promptFindings program table {}
  expect (rows.size == 402 && rows.all (·.status == "EVIDENCE_GAP")) "prompt certificates still need visits"
  let first : Guide.PromptSource := {scene := "seen0414.ss",line := 695,serial := "00002390"}
  let earlier := {first with line := 694,serial := "00002380"}
  let wrong := fun (c : Cursor) src =>
    let row := Verify.promptFinding program {} "probe" {cursor := c} src
    row.status == "ERROR" && row.message.startsWith "uncertified VM"
  expect (wrong ⟨414,276⟩ earlier) "intervening numbered message"
  expect (wrong ⟨414,288⟩ first && wrong ⟨415,214⟩ first) "wrong prompt menu or scene"
  let some sil := (table.bindings.find? (·.scriptMenuId == "1426:196")).bind (·.promptSource)
    | throw "missing trailing silence"
  expect (wrong ⟨1426,76⟩ {sil with trailingSilence := some "04027950"} &&
    wrong ⟨1426,76⟩ {sil with trailingSilence := none}) "wrong or missing trailing silence"
  let scopeRow := Verify.promptFinding program {} "scope"
    {cursor := ⟨422,322⟩,scope := some (.bin .eq (.read ⟨.f,128⟩) (.lit 1),true)}
    {scene := "seen0422.ss",line := 518,serial := "00041360"}
  expect (scopeRow.status == "ERROR") "incompatible April 22 prompt guard"
  -- Last case preserves the entire forward path but injects an external entry.
  for (id,sid,pc,op,msg) in [
      ("0415:1500",415,586,Op.nar (some 999),"uncertified VM"),
      ("0414:722",414,287,.go 330,"uncertified VM"),
      ("1002:18",9070,0,.returnmenu,"uncertified VM"),
      ("6428:774",6428,250,.go 899,"uncertified VM"),
      ("6428:4457",6428,1397,.nar none,"uncertified alternate"),
      ("0414:697",414,274,.go 276,"unexpected VM entry")] do
    let some sc := program.findScene? sid | throw "missing prompt scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    let focus := {table with bindings := table.bindings.filter (·.scriptMenuId == id)}
    expect ((Verify.promptFindings mutant focus {}).any fun r => r.status == "ERROR" && r.message.startsWith msg)
      s!"prompt mutant {sid}:{pc}"

private def exitTests (c : Verify.Catalog) (book : Array Guide.Section) : Test Unit := do
  -- The final-report audit takes no corpus or replay proofs.
  let audit := fun p sections => Verify.exitExclusionFindings p (Solver.buildGraph p #[]) c sections
  let exits := (book.flatMap Verify.badgeClaims).filter (·.badge.effect == "exit")
  expect (exits.size == 163 && (audit program book).isEmpty) "route exit coverage"
  let focus := fun id => book.filterMap fun ch =>
    if ch.nodes.any (·.id == id) then some {ch with nodes := ch.nodes.map fun n =>
      if n.id == id then n else {n with routeBadges := #[]}} else none
  let rejects := fun p sections key => (audit p sections).any fun row =>
    row.id == key && row.status == "ERROR" && row.kind == "exitExclusion"
  -- A real Kotomi entry cannot be declared an exit.
  let reversed := (focus "apr18_0400").map fun ch => {ch with nodes := ch.nodes.map fun n =>
    if n.id == "apr18_0400" then {n with routeBadges := #[⟨"left","exit","kotomi"⟩]} else n}
  expect (rejects program reversed "apr18_0400:exit:kotomi") "inverted Kotomi exit"
  -- Redirect a school answer and an AFTER STORY answer. Also corrupt
  -- the forced menu index that keeps the sisters' routes closed days later.
  for (sid,pc,op,id,route) in [
      (4418,183,Op.jump 4800 104,"apr18_0410","kotomi"),
      (6800,4468,.jump 6802 1989,"after_story_0800","naoyuki"),
      (3422,286,.set ⟨.f,1089⟩ (.lit 1),"apr15_0040","kyou")] do
    let some sc := program.findScene? sid | throw "missing exit scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    expect (rejects mutant (focus id) s!"{id}:exit:{route}") s!"exit bypass {sid}:{pc}"

private def edgeFlowTests (c : Verify.Catalog) : Test Unit := do
  let some ch := c.chapters["public/apr-14"]? | throw "missing prologue"
  let some edge := ch.edges.find? (·.fromId == "apr14_0010") | throw "missing first edge"
  let key := ch.sectionId ++ "/" ++ edge.id
  let check := fun (p : Program) (chapter : Guide.Section) kind id status =>
    (Verify.graphFindings p c chapter {} {}).any fun r =>
      r.kind == kind && r.id == id && r.status == status && r.steps.isNone
  expect (check program ch "edge" key "EVIDENCE_GAP") "local path substituted for a title witness"
  let rest := ch.edges.filter (·.id != edge.id)
  expect (check program {ch with edges := rest} "missingSuccessor"
    (edge.fromId ++ " → " ++ edge.to) "ERROR") "unreported deleted direct successor"
  let forged := {ch with edges := rest.push {edge with to := "apr14_0050"}}
  expect (check program forged "edge" key "ERROR") "accepted an edge across a mapped question"
  let some sc := program.findScene? 414 | throw "missing first day"
  let code := sc.code.set! 5 {sc.code[5]! with op := .go 287}
  let mutant := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 414 then {sc with stream := .flat code} else s}
  expect (check mutant ch "edge" key "ERROR") "VM bypass of first question escaped certification"
  expect (check mutant ch "missingSuccessor" "apr14_0010 → apr14_0050" "ERROR")
    "VM bypass did not expose its new direct successor"
  -- One arm ends the run. The surviving arm still requires its edge.
  let fork := (sc.code.set! 5 {sc.code[5]! with op := .test (.read ⟨.g,0⟩) sc.code.size}).push
    {sc.code[5]! with op := .returnmenu}
  let split := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 414 then {sc with stream := .flat fork} else s}
  expect (check split {ch with edges := rest} "missingSuccessor" "apr14_0010 → apr14_0020" "ERROR")
    "title exit hid the other successor"
  -- An absent intermediate mapping cannot justify a static shortcut.
  let incomplete := {c with goals := c.goals.erase "apr14_0020"}
  let gaps := Verify.graphFindings program incomplete forged {} {}
  expect (gaps.any (fun r => r.kind == "cardMapping" && r.id == "apr14_0020") &&
    !gaps.any (fun r => r.status == "ERROR" && (r.kind == "missingSuccessor" || r.id == key)))
    "partial chapter treated as a complete frontier"
  for (sectionId,x,y) in [("after-story","after_story_0630","after_story_0640"),
      ("fuuko","fuuko_1070","fuuko_1080"),
      ("public/apr-15","apr15_0030","apr15_0050"),
      ("public/apr-17","apr17_0430","apr17_0570"),
      ("after-story","after_story_0690","after_story_0790"),
      ("kotomi","kotomi_0030","kotomi_0050"),
      -- Nested callers, a prior answer at three bindings, and a long
      -- automatic continuation across widening.
      ("public/apr-22","apr22_0800","apr22_0820"),
      ("public/apr-23","apr23_0160","apr23_0180"),
      ("misae","misae_0110","misae_0140"),
      ("kotomi","kotomi_0110","kotomi_0250"),
      ("nagisa","nagisa_1170","nagisa_1180"),
      ("yukine","yukine_0581","yukine_0582"),
      ("sunohara","sunohara_0070","sunohara_0100"),
      ("public/apr-16","apr16_0330","apr16_0350"),
      ("public/apr-21","apr21_0373","apr21_0420"),
      ("public/apr-23","apr23_0030","apr23_0050"),
      -- Split an arbitrary persistent integer, follow a shared return,
      -- and pair school menu history with a restored and a fresh register.
      ("nagisa","nagisa_0290","nagisa_0300"),
      ("tomoyo","tomoyo_0810","tomoyo_0830"),
      ("after-story","after_story_0963","after_story_0980"),
      ("after-story","after_story_1260","after_story_1270"),
      ("after-story","after_story_1560","after_story_1580"),
      -- Dominating guards, persistent bits and the clear/grant implication.
      ("nagisa","nagisa_1310","nagisa_1330"),
      ("nagisa","nagisa_1340","nagisa_1360"),
      ("nagisa","nagisa_1790","nagisa_1810"),
      ("tomoyo","tomoyo_0910","tomoyo_0921"),
      ("yukine","yukine_0582","yukine_0590"),
      -- Ordered history, both answers at one cursor and roster variants.
      ("public/apr-23","apr23_0210","apr23_0220"),
      ("fujibayashi","fujibayashi_0520","fujibayashi_0540"),
      ("fujibayashi","fujibayashi_0530","fujibayashi_0670"),
      ("nagisa","nagisa_1620","nagisa_1660")] do
    let some sectionData := c.chapters[sectionId]? | throw "missing frontier chapter"
    let edges := sectionData.edges.filter fun e => e.fromId != x || e.to != y
    expect (edges.size < sectionData.edges.size &&
      check program {sectionData with edges} "missingSuccessor" (x ++ " → " ++ y) "ERROR")
      s!"lost return, shared cursor or scoped successor from {x}"
  for (sid,pc,op) in [(6429,117,Op.go 144),(6729,80,.go 107),(5430,2489,.go 2496)] do
    let some sc := program.findScene? sid | throw "missing progress scene"
    let code := sc.code.set! pc {sc.code[pc]! with op}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    expect (!EdgeFlow.Progress.audit mutant) s!"unchecked progress entry {sid}:{pc}"
  let some tomoyo := c.chapters["tomoyo"]? | throw "missing bit frontier"
  let idx := Verify.sectionIndex c tomoyo
  let some sc := program.findScene? 7500 | throw "missing bit writer"
  let code := sc.code.set! 2869 {sc.code[2869]! with op := .set ⟨.g,13⟩ (.lit 2)}
  let nonbit := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 7500 then {sc with stream := .flat code} else s}
  for (p,expected) in [(program,true),(nonbit,false)] do
    let some cs := EdgeFlow.returns p (EdgeFlow.callers p) | throw "invalid return index"
    let cone := EdgeFlow.cone p cs idx (EdgeDisplay.graph p)
    let arbitrary := EdgeFlow.frontier p cs idx {} cone "tomoyo_0910" ⟨2511,668⟩
    expect (arbitrary.any fun cut => cut.1.contains "tomoyo_0931") "assumed an imported bit"
    let fresh := EdgeFlow.fresh p cs idx {} cone "tomoyo_0910" ⟨2511,668⟩
    expect (fresh.isSome == expected) "ignored a non-binary writer"
  let row := Verify.finding "choiceRef" "unmapped" "EVIDENCE_GAP" "" none
  let fallback := Verify.HistoryCoverage.record {} row none
  let witness := Verify.finding "choiceRef" "witness" "PASS" "replayed" (some 5)
  let counts := fallback.record witness none
  let replay := Verify.historyVerdict witness none "refuted"
  let certified := Verify.historyVerdict witness (some true) "refuted"
  expect (replay.status == "PASS" && replay.steps == witness.steps &&
    replay.message.endsWith "[replayOnly: unsupported static history]" && certified.message == witness.message)
    "replay-only history is indistinguishable from a static certificate"
  expect (counts.declared == 2 && counts.staticallyCertified == 0 &&
    counts.replayOnly == #["witness"] && counts.unsupportedFallback == #["unmapped"])
    "unsupported histories merged into static successes"
  for (chapter,sid,pc,dst,key) in [
      ("tomoyo",2511,408,589,"tomoyo_0810 → tomoyo_0840"),
      ("after-story",6800,7495,7492,"after_story_1560 → after_story_1570")] do
    let some sectionData := c.chapters[chapter]? | throw "missing redirect chapter"
    let some sc := program.findScene? sid | throw "missing redirect scene"
    let code := sc.code.set! pc {sc.code[pc]! with op := .go dst}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == sid then {sc with stream := .flat code} else s}
    expect (check mutant sectionData "missingSuccessor" key "ERROR") s!"missed redirect {key}"
  -- Force a return to the preceding question instead of testing the answer.
  let some quiz := c.chapters["misae"]? | throw "missing Misae"
  let some scene := program.findScene? 7500 | throw "missing Misae scene"
  let retry := scene.code.set! 423 {scene.code[423]! with op := .go 419}
  let changed := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 7500 then {scene with stream := .flat retry} else s}
  expect (check changed quiz "missingSuccessor" "misae_0110 → misae_0060" "ERROR")
    "lost the new retry on a projected menu option"
  let some april := c.chapters["public/apr-15"]? | throw "missing April 15"
  let some question := program.findScene? 3415 | throw "missing shared question"
  let redirected := question.code.set! 44 {question.code[44]! with op := .jump 415 509}
  let bypass := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 3415 then {question with stream := .flat redirected} else s}
  expect (check bypass april "missingSuccessor" "apr15_0030 → apr15_0110" "ERROR")
    "projected option missed a redirect past the next question"
  let some endDay := c.chapters["public/apr-26"]? | throw "missing April 26"
  expect (!(Verify.graphFindings program c endDay {} {}).any fun r =>
    r.kind == "missingSuccessor" && r.status == "ERROR")
    "lost the F11 gate on the chapter exit"
  -- Remove one simultaneous arm at the 44-site display and one ending
  -- reached only after the latch test. Neither has a replay witness here.
  let some star := c.chapters["fuuko"]? | throw "missing star chapter"
  let dropped := star.edges.filter fun e =>
    ![("fuuko_1660","fuuko_1670"),("fuuko_1740","fuuko_1870")].contains (e.fromId,e.to)
  let missing := Verify.graphFindings program c {star with edges := dropped} {} {}
  for key in ["fuuko_1660 → fuuko_1670","fuuko_1740 → fuuko_1870"] do
    expect (missing.any fun r => r.kind == "missingSuccessor" && r.id == key &&
      r.status == "ERROR" && r.steps.isNone) s!"missed projected successor {key}"
  let some endScene := program.findScene? 1517 | throw "missing ending latch"
  let bad := endScene.code.set! 76 {endScene.code[76]! with op := .go 89}
  let diverted := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 1517 then {endScene with stream := .flat bad} else s}
  expect (check diverted star "missingSuccessor" "fuuko_1740 → fuuko_1850" "ERROR")
    "ignored a forced loss after the shared display"
  -- Scene 7000 returns to the instruction immediately after this call.
  let some story := c.chapters["after-story"]? | throw "missing AFTER STORY"
  let some caller := program.findScene? 6800 | throw "missing caller"
  let redirected := caller.code.set! 4354 {caller.code[4354]! with op := .go 4467}
  let bypass := {program with sceneTable := program.sceneList.map fun s =>
    if s.id == 6800 then {caller with stream := .flat redirected} else s}
  expect (check bypass story "missingSuccessor" "after_story_0630 → after_story_0790" "ERROR")
    "ignored changed caller continuation"
  let some src := ch.nodes.find? (·.id == "apr14_0110") | throw "missing chapter exit"
  let some j := src.jumps[0]? | throw "missing transition"
  let wrong := {src with jumps := #[{j with target := ⟨"after-story","after_story_0010"⟩}]}
  let changed := {ch with nodes := ch.nodes.map fun n => if n.id == src.id then wrong else n}
  expect ((Verify.jumpFindings program c changed {} {}).any fun r =>
    r.id == Verify.jumpKey wrong 0 && r.status == "ERROR" && r.message == "no certified VM jump interval")
    "accepted an unreachable cross-chapter target"

private def guideTests (data : Guide.SaveData) (sections : Array Guide.Section) (table : Guide.Menus) (skipCauses : Guide.SkipCauses) : Test (Nat × Nat) := do
  expect (sections.size == 24 && table.hidden.size == 16 && table.bindings.size == 401 && skipCauses.causes.size == 49 && program.scenes.size == 212) "input inventory"
  let mut refs := 0
  for chapter in sections do
    for n in chapter.nodes do
      let links := ((n.comment.bind (·.selectRefs)).getD #[])
      refs := refs + links.size
    for e in chapter.edges do
      let some w := e.endingWitness | continue
      let some id := ((w.scene.drop 4).dropRight 3).toNat? | throw w.scene
      let state ← atSource id w.line
      let some ins := state.cursor.bind (program.fetch ·) | throw e.id
      if let some serial := w.serial then expect (ins.op == .nar serial.toNat?) e.id
      if let some asset := w.asset then
        let .event (.background n) := ins.op | throw e.id
        expect ((String.mk (Nat.toDigits 16 n)).toLower == asset) e.id
  expect (refs > 0) "expected stored guide selectRefs"
  let occurrences := table.bindings.size
  let physical := (Verify.gameMenus program).size
  expect (physical == 309) s!"expected 309 physical script menus, found {physical}"
  -- Catalog checks coverage at every physical cursor, including hidden menus and partner variants.
  let c ← Verify.catalog program sections table
  deadlineTests c sections
  plannerTargetTests c sections table
  promptAnchorTests table
  exitTests c sections
  edgeFlowTests c
  castDispatchTests c table
  guidanceDispatchTests c sections table
  routeEntryTests c sections
  eventGrantTests c
  graduationTests c sections
  quizTests c table
  menuAvailabilityTests c table
  hiddenDispatchTests c table
  menuPartitionTests sections c table
  endingBindingTests c sections table
  continuationTests c sections table
  awardPolicyTests
  skillPanelTests c sections table
  endingReturnTests c sections table
  achievementCardTests c data
  saveMetaTests c data
  saveProgressTests c data
  sessionTests
  schoolArchiveTests c data
  skipBypassTests sections c skipCauses
  skipCutTests sections c skipCauses
  skipArmTests sections c skipCauses
  skipFlowTests sections c skipCauses
  persistentAwardTests c sections
  comboTests c data
  routeExclusionTests c
  rapTests c data
  formulaForkTests c
  formulaArmTests c
  formulaDispatchTests c
  formulaTruthTests c
  return (occurrences, physical)

private def tagsCacheKeyTest : IO Unit := do
  let obs1 : Observation := ⟨⟨100, 1⟩, some (.choose 0), none, none, 0⟩
  let obs2 : Observation := ⟨⟨100, 2⟩, some .advance, none, none, 0⟩
  let card1 : CardSite := ⟨"card_1", obs1, none, false, false, #[]⟩
  let card2 : CardSite := ⟨"card_2", obs2, none, false, false, #[]⟩
  let tag1 : Verify.Tag := ⟨"sec_a", card1, #["dst_1"]⟩
  let tag2 : Verify.Tag := ⟨"sec_b", card2, #["dst_2"]⟩
  let mkTags (arms atoms : List String) (guards hist : List Cursor) (sites : List (Cursor × Array Verify.Tag)) : Verify.Tags :=
    ({
      formulaArms := Std.HashSet.ofList arms
      formulaAtoms := Std.HashSet.ofList atoms
      availabilityGuards := Std.HashSet.ofList guards
      historySites := Std.HashSet.ofList hist
    } : Verify.Tags).withSites (Std.HashMap.ofList sites)
  let base := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag1]), (⟨100, 2⟩, #[tag2])]
  let reordered := mkTags ["arm_b", "arm_a"] ["atom_2", "atom_1"] [⟨40, 2⟩, ⟨30, 1⟩] [⟨20, 2⟩, ⟨10, 1⟩] [(⟨100, 2⟩, #[tag2]), (⟨100, 1⟩, #[tag1])]
  unless base.cacheKey == reordered.cacheKey do
    throw (IO.userError "Tags.cacheKey differed for identical sets inserted in different order")
  let diffArm := mkTags ["arm_a", "arm_c"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag1]), (⟨100, 2⟩, #[tag2])]
  let diffAtom := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_3"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag1]), (⟨100, 2⟩, #[tag2])]
  let diffGuard := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 3⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag1]), (⟨100, 2⟩, #[tag2])]
  let diffHist := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 3⟩] [(⟨100, 1⟩, #[tag1]), (⟨100, 2⟩, #[tag2])]
  let diffSite := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[{ tag1 with destinations := #["dst_x"] }]), (⟨100, 2⟩, #[tag2])]
  let diffOrder := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag1, tag2])]
  let diffOrderRev := mkTags ["arm_a", "arm_b"] ["atom_1", "atom_2"] [⟨30, 1⟩, ⟨40, 2⟩] [⟨10, 1⟩, ⟨20, 2⟩] [(⟨100, 1⟩, #[tag2, tag1])]
  if base.cacheKey == diffArm.cacheKey then throw (IO.userError "Tags.cacheKey ignored formulaArms change")
  if base.cacheKey == diffAtom.cacheKey then throw (IO.userError "Tags.cacheKey ignored formulaAtoms change")
  if base.cacheKey == diffGuard.cacheKey then throw (IO.userError "Tags.cacheKey ignored availabilityGuards change")
  if base.cacheKey == diffHist.cacheKey then throw (IO.userError "Tags.cacheKey ignored historySites change")
  if base.cacheKey == diffSite.cacheKey then throw (IO.userError "Tags.cacheKey ignored sites change")
  if diffOrder.cacheKey == diffOrderRev.cacheKey then throw (IO.userError "Tags.cacheKey ignored per-cursor Tag ordering")

private def verifyBatchMutationsTest : IO Unit := do
  let code := Code.flat #[⟨10, .returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1, 1, .lit 1⟩], g 0, #[], #[]⟩
  let emptySection (id : String) : Guide.Section := {
    sectionId := id, route := id, subgraphs := #[], nodes := #[], edges := #[]
  }
  let emptyMenus : Guide.Menus := {}
  let emptySkip : Guide.SkipCauses := {}
  let emptySave : Guide.SaveData := {}
  let mkNode (id : String) : Guide.Node := {
    id, kind := "scene", jumps := #[], routeBadges := #[]
    scriptPoints := some #[{ scene := "seen0001.ss", line := 10 }]
  }
  IO.FS.withTempDir fun dir => do
    let corpusFile := dir / "corpus.json"
    let trace : Verify.Trace := ⟨.steamDefault, #[(.enter 0, 1), (.advance, 1)]⟩
    Verify.writeTapes #[trace] corpusFile
    let dataA := dir / "data-a"
    let dataB := dir / "data-b"
    IO.FS.createDirAll (dataA / "locales")
    IO.FS.createDirAll (dataB / "locales")
    let outA1 := dir / "out-a1.json"
    let outB := dir / "out-b.json"
    let outErr := dir / "out-err.json"
    let outA2 := dir / "out-a2.json"
    let outACross := dir / "out-a-cross.json"
    let outTargetOk := dir / "out-target-ok.json"
    let outTargetUnknown := dir / "out-target-unknown.json"
    let outTargetBadDomain := dir / "out-target-bad-domain.json"
    let outDeadlines := dir / "out-deadlines.json"
    let outDeadlinesBadSection := dir / "out-deadlines-bad-section.json"
    let outDeadlinesBadTarget := dir / "out-deadlines-bad-target.json"
    let plannerGraphFile := dir / "planner-graph.json"
    IO.FS.writeFile plannerGraphFile (String.intercalate "\n" [
      "{",
      "  \"sections\": [\"sec-a\"], \"questions\": {}, \"clearTargets\": {},",
      "  \"schoolClear\": 0, \"spend\": {\"kind\": \"spend\", \"flag\": 32},",
      "  \"fullOrbRequirements\": {},",
      "  \"preferences\": {\"preferred\": [], \"explore\": []},",
      "  \"campaignPolicy\": {\"schoolOrder\": [], \"afterOrbOrder\": [],",
      "    \"refresh\": \"a_node\", \"wish\": \"a_node\", \"trueEnd\": \"a_node\", \"completionKey\": \"a_node\"},",
      "  \"roots\": { \"school\": \"a_node\", \"after\": \"a_node\" },",
      "  \"targets\": [",
      "    { \"id\": \"a_node\", \"kind\": \"event\", \"routes\": [[]] },",
      "    { \"id\": \"other_node\", \"kind\": \"event\", \"routes\": [[]] }",
      "  ],",
      "  \"completionKeys\": { \"a_node\": [\"a_node\"], \"other_node\": [\"other_node\"] },",
      "  \"events\": [],",
      "  \"hints\": [],",
      "  \"clears\": {},",
      "  \"menus\": [],",
      "  \"forks\": {},",
      "  \"nodes\": [",
      "    { \"id\": \"a_node\", \"section\": 0, \"edges\": [] },",
      "    { \"id\": \"other_node\", \"section\": 0, \"edges\": [] }",
      "  ],",
      "  \"school\": { \"requires\": 0, \"overwriteAnswer\": true, \"records\": [] },",
      "  \"transfers\": { \"keys\": [], \"runs\": [] },",
      "  \"endings\": [],",
      "  \"resumes\": [],",
      "  \"savePoints\": [],",
      "  \"saveChoices\": {},",
      "  \"saveDates\": {},",
      "  \"saveRequirements\": {},",
      "  \"replayClear\": 0,",
      "  \"safeTags\": {},",
      "  \"endingSummaries\": []",
      "}"
    ] ++ "\n")
    let graph ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile plannerGraphFile))
    let fields ← IO.ofExcept graph.getObj?
    if (Lean.fromJson? (α := Verify.Planner.Export) (.obj (fields.erase compare "completionKeys"))).isOk then
      throw (IO.userError "planner export accepted a missing completion map")
    let summaryFile := dir / "summary.json"
    let manifestFile := dir / "manifest.json"
    let manifest : Verify.BatchMutationManifest := {
      schemaVersion := 1
      resultsOutput := some summaryFile.toString
      cases := #[
        { id := "case-a1", dataDir := dataA.toString, output := outA1.toString, sectionId := some "sec-a", only := some "badges", strict := true },
        { id := "case-b", dataDir := dataB.toString, output := outB.toString, sectionId := some "sec-b", only := some "badges", strict := true },
        { id := "case-unknown-section", dataDir := dataA.toString, output := outErr.toString, sectionId := some "missing", only := some "badges", strict := true },
        { id := "case-a2", dataDir := dataA.toString, output := outA2.toString, sectionId := some "sec-a", only := some "badges", strict := true },
        { id := "case-a-cross-sec", dataDir := dataA.toString, output := outACross.toString, sectionId := some "sec-a2", only := some "badges", strict := true },
        { id := "case-target-ok", dataDir := dataA.toString, output := outTargetOk.toString, only := some "planner", targetId := some "a_node", plannerGraph := some plannerGraphFile.toString, strict := true },
        { id := "case-target-unknown", dataDir := dataA.toString, output := outTargetUnknown.toString, only := some "planner", targetId := some "missing_target", plannerGraph := some plannerGraphFile.toString, strict := true },
        { id := "case-target-bad-domain", dataDir := dataA.toString, output := outTargetBadDomain.toString, only := some "badges", targetId := some "a_node", strict := true },
        { id := "case-deadlines", dataDir := dataA.toString, output := outDeadlines.toString, only := some "deadlines", plannerGraph := some plannerGraphFile.toString, strict := true },
        { id := "case-deadlines-bad-section", dataDir := dataA.toString, output := outDeadlinesBadSection.toString, sectionId := some "sec-a", only := some "deadlines", strict := true },
        { id := "case-deadlines-bad-target", dataDir := dataA.toString, output := outDeadlinesBadTarget.toString, only := some "deadlines", targetId := some "a_node", strict := true }
      ]
    }
    IO.FS.writeFile manifestFile ((Lean.toJson manifest).pretty ++ "\n")
    let menusA : Guide.Menus := {
      nodeAvailability := ({} : Std.HashMap String Guide.NodeAvailability)
        |>.insert "a_node" { availability := .picked ⟨"sec-a", "a_node"⟩, guards := #[], target := some "a_node" }
        |>.insert "a2_node" { availability := .picked ⟨"sec-a2", "a2_node"⟩, guards := #[], target := some "a2_node" }
    }
    let deadlineNode : Guide.Node := {
      mkNode "a_node" with
      routeDeadlines := some #[{ kind := "lastChance", choiceId := "a_node", route := "unknown_route" }]
    }
    let loader : System.FilePath → IO (Array Guide.Section × Guide.Menus × Guide.SkipCauses × Guide.SaveData) := fun path => do
      if path == dataA then
        pure (#[
          { emptySection "sec-a" with nodes := #[deadlineNode] },
          { emptySection "sec-a2" with nodes := #[mkNode "a2_node"] }
        ], menusA, emptySkip, emptySave)
      else if path == dataB then
        pure (#[{ emptySection "sec-b" with nodes := #[mkNode "b_node"] }], emptyMenus, emptySkip, emptySave)
      else
        throw (IO.userError s!"unexpected dataDir {path}")
    Verify.verifyBatchMutations p manifestFile corpusFile loader
    let summaryJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile summaryFile))
    let summary ← IO.ofExcept (Lean.fromJson? (α := Verify.BatchMutationSummary) summaryJson)
    unless summary.schemaVersion == 1 do
      throw (IO.userError s!"unexpected batch summary schemaVersion {summary.schemaVersion}")
    unless summary.cacheHits == 5 && summary.cacheMisses == 2 do
      throw (IO.userError s!"expected 5 cache hits and 2 misses, got {summary.cacheHits} hits and {summary.cacheMisses} misses")
    let ids := summary.cases.map (·.id)
    unless ids == #[
      "case-a1", "case-b", "case-unknown-section", "case-a2", "case-a-cross-sec",
      "case-target-ok", "case-target-unknown", "case-target-bad-domain",
      "case-deadlines", "case-deadlines-bad-section", "case-deadlines-bad-target"
    ] do
      throw (IO.userError s!"batch summary cases out of manifest order: {repr ids}")
    let hits := summary.cases.map (·.cacheHit)
    unless hits == #[false, false, false, true, true, true, true, false, true, false, false] do
      throw (IO.userError s!"unexpected cacheHit flags: {repr hits}")
    let codes := summary.cases.map (·.exitCode)
    unless codes == #[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] do
      throw (IO.userError s!"unexpected batch case exit codes: {repr codes}")
    let unknownErr := summary.cases[6]!.error.getD ""
    unless (unknownErr.splitOn "unknown planner target missing_target").length > 1 do
      throw (IO.userError s!"expected unknown planner target error, got: {unknownErr}")
    let badDomainErr := summary.cases[7]!.error.getD ""
    unless (badDomainErr.splitOn "--target requires --only planner").length > 1 do
      throw (IO.userError s!"expected --target domain error, got: {badDomainErr}")
    let badDeadlinesSecErr := summary.cases[9]!.error.getD ""
    unless (badDeadlinesSecErr.splitOn "--only deadlines cannot be combined with --section").length > 1 do
      throw (IO.userError s!"expected --only deadlines section error, got: {badDeadlinesSecErr}")
    let badDeadlinesTargetErr := summary.cases[10]!.error.getD ""
    unless (badDeadlinesTargetErr.splitOn "--target requires --only planner").length > 1 do
      throw (IO.userError s!"expected --only deadlines target error, got: {badDeadlinesTargetErr}")
    for outFile in #[outA1, outB, outA2, outACross, outTargetOk, outDeadlines] do
      unless ← outFile.pathExists do
        throw (IO.userError s!"expected isolated report file at {outFile}")
    let targetReportJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile outTargetOk))
    let targetReport ← IO.ofExcept (Lean.fromJson? (α := Verify.Report) targetReportJson)
    let targetFindingIds := targetReport.results.map (·.id)
    unless targetFindingIds == #["target/a_node"] do
      throw (IO.userError s!"expected only target/a_node finding, got {repr targetFindingIds}")
    let deadlinesReportJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile outDeadlines))
    let deadlinesReport ← IO.ofExcept (Lean.fromJson? (α := Verify.Report) deadlinesReportJson)
    let deadlinesFindingIds := deadlinesReport.results.map (·.id)
    unless deadlinesFindingIds == #["deadline/a_node/0:a_node:unknown_route"] do
      throw (IO.userError s!"expected only deadline finding, got {repr deadlinesFindingIds}")

open Clannad.Solver Clannad.Verify in
private def forkMutants : Test Unit := do
  let driver := Scene.mk 1 #[] (.flat #[⟨1,.call 2 0⟩,⟨2,.call 2 0⟩,⟨3,.returnmenu⟩])
  for op in [Op.ret,.call 2 0] do
    let p := Program.mk [driver,Scene.mk 2 #[] (.flat #[⟨1,op⟩])] #[] (g 0) #[] #[]
    let start : Solver.Path := {state := {cursor := some ⟨1,0⟩}}
    let run : InputRun := {start := {path := start}, tape := {}}
    let (stop,_,_) := scanInputs p (buildGraph p #[]) {} run {} false
    let fork := continueFork p start
    expect (fork.state.cursor.isNone == (op == .ret) && fork.state == stop.path.state)
      "confused two calls with unbounded recursion"
  -- Only the skipped narration between setting and clearing G1 permits a promotion.
  for enabled in [true,false] do
    let scene := Scene.mk 1 #[] (.flat #[⟨1,.syscom enabled⟩,⟨2,.set (g 1) (.lit 1)⟩,
      ⟨3,.nar none⟩,⟨4,.set (g 1) (.lit 0)⟩,⟨5,.returnmenu⟩])
    let p := Program.mk [scene] #[⟨1,1,.lit 1⟩,⟨2,1,.read (g 0)⟩] (g 0) #[⟨1,.read (g 1),1⟩] #[]
    let some start := ({} : Solver.Path).step p (.enter 0) | throw "missing donor"
    let donor : InputRun := {start := {path := start}, tape := {}}
    let title := guardedEntry p (buildGraph p #[]) {} 1 (.lit 1,true) (Thunk.mk fun _ => #[donor])
    expect (title.isSome == enabled) "missed a legal interrupt or invented a disabled one"
  -- A foreign counter-incrementing menu loop must still terminate.
  let counterMenu := Scene.mk 1 #[] (.flat #[
    ⟨1,.menu (f 0) #[⟨2,none⟩]⟩,
    ⟨2,.set (f 1) (.bin .add (.read (f 1)) (.lit 1))⟩,
    ⟨3,.go 0⟩])
  let cp := Program.mk [counterMenu] #[] (g 0) #[] #[]
  let cStart : Solver.Path := {state := {cursor := some ⟨1,0⟩}}
  let cFork := continueFork cp cStart
  let (cScan,_,_) := scanInputs cp (buildGraph cp #[]) {} {start := {path := cStart}, tape := {}} {} false
  expect (cFork.state.regs.read (f 1) == 128 && cScan.path.state.regs.read (f 1) == 128)
    "counter-incrementing menu loop did not hit the bounded visit cap"

private def blockTests : Test Unit := do
  let localKey : Slot := ⟨.f,1⟩
  let source : Slot := ⟨.g,2⟩
  let scene := Scene.mk 1 #[] (.flat #[
    ⟨1,.set localKey (.read source)⟩, ⟨2,.test (.read localKey) 4⟩,
    ⟨3,.set localKey (.lit 7)⟩, ⟨4,.go 5⟩, ⟨5,.set localKey (.lit 9)⟩,
    ⟨6,.menu localKey #[⟨1,some 1⟩]⟩])
  let p := Program.mk [scene] #[] source #[] #[]
  let g := Solver.buildGraph p #[]
  let sparse := Solver.buildGraph (Program.mk [{scene with id := 99999}] #[] source #[] #[]) #[]
  expect (g.vertex ⟨0,0⟩ == g.nodes.size && g.vertex ⟨1,6⟩ == g.nodes.size &&
      sparse.vertex ⟨99999,2⟩ == 2 && sparse.vertex ⟨1,2⟩ == sparse.nodes.size)
    "scene directory aliased a gap, an invalid PC or a sparse scene"
  let needed := Solver.bitMask g.slots localKey
  let src := Solver.bitMask g.slots source
  let write := Solver.Effect.compile g.slots (.set localKey (.read source))
  let update := write.pull 0 6 1 2 needed {} {}
  expect (update.label == 0 && update.live == src && update.live != needed)
    "backward transfer retained the overwritten value or dropped the source"
  let branch := Solver.Effect.compile g.slots (.test (.read localKey) 4)
  expect ((branch.pull 1 6 2 4 {} src {}).live == needed.or src &&
    (branch.pull 1 6 2 2 {} src {}).live == RegMask.empty)
    "branch summary confused equal and distinct continuations"
  let call := Solver.Effect.call.pull 0 6 1 7 needed {} src
  expect (call.caller == src.or needed && (Solver.Effect.ret.pull 2 6 0 0 {} {} call.caller).live == call.caller)
    "return port dropped live caller registers"
  expect (!(Solver.distanceBound 2 2 3).all (3 < ·) && (Solver.distanceBound 2 2 3).all (2 < ·) &&
    !(Solver.distanceBound 3 2 4).all (0 < ·) && (Solver.distanceBound 1 2 0).all (5 < ·))
    "automatic block overtook an earlier heap winner or stopped a winning child"
  let table := BigStep.compile p g (fun _ => false)
  for (pc, op) in [(0,Op.set localKey (.lit 1)), (1,.test (.read localKey) 2),
      (3,.go 2), (5,.go 0)] do
    expect (BigStep.checked p g table ⟨1,pc⟩ op).isNone "accepted a forged automatic instruction"
  let some entry := table[0]?.join | throw "missing automatic summary"
  let log := fun (xs : List Cursor) (_ : Solver.FastStore) (atTest : Option Cursor) (_ : Expr) =>
    atTest.toList ++ xs
  for (value, expected, count) in [(0,9,3),(1,7,4)] do
    let s : State := {cursor := some entry.1, regs := [(source,value)]}
    let out := BigStep.run log entry.2 (.ofStore s.regs) [] 0 g.nodes.size
    expect (out.pos == ⟨1,5⟩ && out.steps == count && out.log == [⟨1,1⟩] &&
      out.regs.read localKey == expected && replay p s (List.replicate count .advance) ==
        some {s with cursor := some out.pos, regs := out.regs.toStore}) "incorrect guarded menu summary"
  let cut := BigStep.compile p g (fun n => n.pos.pc == 1)
  let some prefixBlock := cut[0]?.join | throw "missing prefix before the observed guard"
  let out := BigStep.run log prefixBlock.2 (.empty) [] 0 g.nodes.size
  expect (out.pos == ⟨1,1⟩ && out.steps == 1 && out.log.isEmpty) "summary crossed an observation"
  let gated := BigStep.compile p g (fun n => n.ins.op matches .go _) true
  let some start := gated[0]?.join | throw "missing gated entry"
  let regs := Solver.FastStore.ofStore [(source,1)] g.slots
  let stopped := BigStep.runWith (fun xs i => if i == 2 then none else some xs) log start.2 regs [] 0 3 true
  expect (stopped.pos == ⟨1,2⟩ && stopped.left == 1 && stopped.log == [⟨1,1⟩] &&
    stopped.regs.read localKey == 1) "dense summary crossed a dynamic search boundary"
  let helper := Scene.mk 2 #[] (.flat #[⟨1,.call 2 2⟩,⟨2,.call 1 0⟩,⟨3,.ret⟩,
    ⟨4,.call 2 4⟩,⟨5,.set localKey (.read source)⟩,⟨6,.ret⟩])
  let cp := Program.mk [scene,helper] #[] source #[] #[]
  expect ((BigStep.leaf? cp ⟨2,0⟩ ⟨2,2⟩).isSome &&
    (BigStep.leaf? cp ⟨2,1⟩ ⟨2,2⟩).isNone && (BigStep.leaf? cp ⟨2,1⟩ ⟨1,0⟩).isNone)
    "leaf summary accepted a wrong destination or skipped a write"
  for (pc, target, count) in [(0,2,2),(3,4,3)] do
    let path : Solver.Path := {state := {cursor := some ⟨2,pc⟩, stack := [⟨1,2⟩], regs := [(source,1)]}}
    let some leaf := BigStep.leaf? cp ⟨2,pc⟩ ⟨2,target⟩
      | throw "missing call summary"
    expect (leaf.steps == count) "wrong leaf cost"
    for steps in [1:count+1] do
      let result := Solver.continueFork cp path (some steps)
      expect (Solver.actionCount result.moves == steps &&
        replay cp path.state (List.replicate steps .advance) == some result.state)
        "leaf summary lost the caller or crossed a partial replay limit"

private def helperTests : Test Unit := do
  let x := g 1
  let y := f 2
  let main := Scene.mk 1 #[] (.flat #[⟨1,.call 2 0⟩,⟨2,.set (f 3) (.read y)⟩,⟨3,.menu y #[]⟩])
  let outer := Scene.mk 2 #[] (.flat #[⟨1,.syscom false⟩,⟨2,.set y (.read x)⟩,⟨3,.call 3 0⟩,
    ⟨4,.syscom true⟩,⟨5,.ret⟩])
  let inner := Scene.mk 3 #[] (.flat #[⟨1,.test (.read y) 3⟩,⟨2,.set y (.lit 7)⟩,
    ⟨3,.ret⟩,⟨4,.set y (.lit 9)⟩,⟨5,.ret⟩])
  let p : Program := ⟨[inner,main,outer], #[⟨1,1,.read y⟩], g 0, #[], #[]⟩
  let graph := Solver.buildGraph p #[]
  let table := BigStep.compile p graph (fun _ => false) true
  let some start := table[graph.vertex ⟨1,0⟩]?.join | throw "missing nested call"
  expect ((BigStep.checked p graph table ⟨2,2⟩ (.call 3 2)).isNone &&
    (BigStep.checked p graph table ⟨3,1⟩ .ret).isNone &&
    (BigStep.checked p graph table ⟨2,0⟩ (.syscom true)).isNone) "accepted a forged helper edge"
  for v in [0,1] do
    let s : State := {cursor := some start.1, stack := [⟨1,2⟩], regs := [(x,v)]}
    for ticks in [:12] do
      let out := BigStep.runWith (fun a _ => some a) (fun a _ _ _ => a)
        start.2 (.ofStore s.regs graph.slots) () 0 ticks s.syscomEnabled
      let endState := {s with
        cursor := some out.pos, regs := out.regs.toStore,
        stack := out.frames ++ s.stack, syscomEnabled := out.enabled}
      expect (out.steps == min ticks 10 && replay p s (List.replicate out.steps .advance) == some endState)
        "a cut lost an inner return port, caller frame, write or syscom effect"
  let denied := graph.vertex ⟨3,4⟩
  let cut := BigStep.runWith (fun a i => if i == denied then none else some a)
    (fun a _ _ _ => a) start.2 (.empty) () 0 10 true
  expect (cut.pos == ⟨3,4⟩ && cut.frames == [⟨2,3⟩,⟨1,1⟩] && cut.left == 4)
    "a blocked return consumed a caller frame"
  let titles : Array Solver.Path := #[{}, {state := {regs := [(y,1)]}},
    {state := {regs := [(y,2)]}}, {state := {regs := [(y,1),(x,3)]}}]
  let seeds := Solver.entryOrigins p graph (Solver.callGraph p graph) titles
  expect (seeds.size == 2 && seeds[1]!.2.state.regs.read x == 3)
    "entry quotient ignored a guard or merged distinct persistent stores"

private def pageTests : Test Unit := do
  let table := SlotTable.ofSlots ((List.range 33).map f)
  let seed : Store := [(f 32,8),(f 16,2),(f 15,1),(f 0,5)]
  let regs := Solver.FastStore.ofStore seed table
  -- The hint points to a different live row in the adjacent page.
  let left := regs.writeHint (f 15) 16 9
  let right := (regs.writeHint (f 16) 16 0).writeHint (g 9) 32 7
  expect (left.toStore == seed.write (f 15) 9 && regs.toStore == seed &&
    right.toStore == (seed.write (f 16) 0).write (g 9) 7)
    "a stale dense index or a sibling update corrupted a register page"
  let mixed := Expr.bin .and (.read (f 15)) (.bin .or (.read (f 16)) (.read (g 9)))
  expect (right.eval mixed == 1 && (right.write (g 9) 0).eval mixed == 0 &&
      (right.write (f 15) 0).eval mixed == 0)
    "dense guard lost an overflow value or treated a cleared register as live"
  let cleared := (left.write (f 32) 0).write (f 0) 5
  expect (cleared.toStore == [(f 0,5),(f 15,9),(f 16,2)])
    "rank reconstruction revived a cleared row or lost an equal-value rewrite"
  let long := (List.range 40).foldl (fun r i => r.write (f 0) i) cleared
  expect ((long.write (f 32) 8).toStore == [(f 32,8),(f 0,39),(f 15,9),(f 16,2)])
    "packed rank sorting mixed old and recent rows across pages"
  let mask := (Solver.bitMask table (f 16)).or (Solver.bitMask table (g 9))
  let project := fun rows => Solver.SeedIndex.project table (Solver.SeedIndex.compile rows) mask
  let shadow : Store := [(f 16,0),(g 9,7),(f 15,1),(f 16,2)]
  expect (project shadow == [(slotCode (g 9),7),(slotCode (f 16),0),(slotCode (f 16),2)] &&
      project shadow != project shadow.reverse)
    "checkpoint projection erased or reordered shadowed rows or dropped an overflow slot"
  let state : Solver.FastState := {regs}
  let (_,equal) := Solver.testEdge state ⟨1,0⟩ (.lit 0) 1
  let (_,taken) := Solver.testEdge state ⟨1,0⟩ (.lit 0) 3
  expect (equal == 0 && taken == 1) "test dispatch folded a distinct alternate edge"

private def sharedReplayTests : Test Unit := do
  let code := Code.flat #[⟨1,.syscom true⟩,
    ⟨2,.menu (g 1) #[⟨1,none⟩,⟨2,none⟩]⟩, ⟨3,.returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1,1,.lit 1⟩], g 0, #[], #[]⟩
  let goal : Observation := ⟨⟨1,2⟩,some .advance,none,none,0⟩
  let menu : Observation := ⟨⟨1,1⟩,some (.choose 0),none,some (.read (g 1),false),0⟩
  let before : State := {cursor := some menu.cursor}
  let scopedOut := {before with regs := [(g 1,1)]}
  expect (lastVisit #[menu] [(scopedOut,0),(before,1)] == some (before,1))
    "visit lookup ignored scope or filtered out the opposing choice"
  let h := Verify.TrackedHistory.project #[menu] #[] {}
  let prefixMoves := [Action.enter 0,.advance,.choose 0]
  expect ((Verify.terminalGuard p menu {} h prefixMoves .advance).isNone &&
    (Verify.terminalGuard p goal {} h prefixMoves .advance).isSome)
    "an earlier menu matched in place of the terminal guard"
  let scan := fun ms => PackedReplay.scanMovesArr p (fun _ n _ => n+1) Nat.add {} 0 ms
  let moves := [(Action.choose 1,1),(.advance,1),(.enter 0,1)]
  expect ((scan moves).any (fun (s,n) => n == 3 && s.regs.read (g 1) == 1) &&
    (scan ((.advance,2)::moves)).isNone)
    "compressed observation lost its endpoint or accepted an illegal suffix"
  let graph := Solver.buildGraph p #[goal]
  let task : Verify.Task := {
    key := ("test","sharedReplay"), plans := [[goal]], covered := fun _ => false
    historySites := {⟨1,1⟩}, titleStateOnly := true
    acceptsFrom := some fun _ start actions _ => start.state.regs.read (g 1) == 1 && actions == [.advance]
    accepts := fun cert => cert.history == [.enter 0,.advance,.choose 1] }
  let (_,hit,diag) := Verify.solvePending p graph graph.returnDistances {task} {} #[{}]
  expect (hit.isSome && diag.checkerRejections == 1)
    "a rejected sibling hid the witness after the shared cut"
  let (titles,_) := Solver.titlePrefixes p #[{}] 12
  expect (titles.any fun t => t.state.regs.read (g 1) == 1)
    "control bucket merged two menu answers with different persistent writes"
  let a := Verify.TraceFeature.branch ⟨1,1⟩ 0
  let b := Verify.TraceFeature.branch ⟨1,1⟩ 1
  let (_,base) := Verify.mergeNovel {} #[a]
  let (novel,later) := Verify.mergeNovel base #[a,b]
  expect (novel && !(Verify.mergeNovel later #[a]).1 && !(Verify.mergeNovel later #[b]).1)
    "a covered arm hid a novel sibling or became novel again"

private def entryBlockTests : IO Unit := do
  let slot : Slot := ⟨.f,0⟩
  let code := Code.flat #[⟨1,.set slot (.lit 1)⟩,⟨2,.set slot (.lit 2)⟩,
    ⟨3,.set slot (.lit 3)⟩,⟨4,.set slot (.lit 4)⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1,1,.lit 1⟩], g 0, #[], #[]⟩
  let goal : Observation := ⟨⟨1,2⟩, some .advance, none, none, 0⟩
  let graph := Solver.buildGraph p #[goal]
  let blocks := BigStep.compile p graph (fun n => n.ins.op matches .test ..) true
  let search ← Solver.newEntrySearch p graph (Solver.callGraph p graph) [goal] #[{}] #[] {} false
    (fun _ cut => cut == 3) (blocks := blocks)
  if (← search 1).isSome || (← search 2).isSome then throw (IO.userError "block exceeded entry budget")
  let some path ← search 3 | throw (IO.userError "failed to resume inside a block")
  unless path.state.regs.read slot == 3 && path.state.cursor == some ⟨1,3⟩ do
    throw (IO.userError "entry block crossed a goal")
  -- The cache ends inside an advance run. Reject a past-end start before
  -- accepting a later candidate that must resume from the exact cut.
  let tape : Verify.Trace := ⟨.steamDefault, #[(.enter 0,1),(.advance,4)]⟩
  let hits : Array Verify.Hit := Array.mkArray 16 ⟨2,3,0⟩ ++ #[⟨6,6,0⟩,⟨4,5,0⟩]
  let task : Verify.Task := {
    key := ("badge","resume"), plans := [], covered := fun _ => false
    indexed := some fun _ => hits
    accepts := fun cert => cert.target.regs.read slot == 4
    acceptsFrom := some fun _ start _ target =>
      start.state.regs.read slot == 3 && target.regs.read slot == 4 }
  let (proved,diags) ← Verify.replayProofsDetailed p #[task] { traces := #[tape] }
  unless (proved[task.key]?.map (·.start)) == some 4 &&
      (diags[task.key]?.map (·.checkerRejections)) == some 16 do
    throw (IO.userError "replay crossed the trace end or resumed at the wrong instruction")
  -- These ports have the same live projection. The second test jumps over
  -- a write, and the intervening narration costs a move but no heap pop.
  let code := Code.flat #[⟨1,.test (.lit 1) 4⟩,⟨2,.nar none⟩,⟨3,.test (.lit 0) 4⟩,
    ⟨4,.set slot (.lit 9)⟩,⟨5,.test (.lit 1) 4⟩,⟨6,.returnmenu⟩]
  let p := {p with sceneTable := [Scene.mk 1 #[] code]}
  let goal := {goal with cursor := ⟨1,4⟩}
  let graph := Solver.buildGraph p #[goal]
  let make := fun skip => Solver.newEntrySearch p graph (Solver.callGraph p graph) [goal]
    #[{}] #[] {⟨1,2⟩} skip (fun _ cut => cut == 4)
  let blocked ← make true
  if (← blocked 6).isSome then throw (IO.userError "test chain crossed a forbidden history site")
  let search ← make false
  if (← search 2).isSome then throw (IO.userError "test chain crossed its pop limit")
  let some path ← search 3 | throw (IO.userError "test chain lost a distinct port or goal")
  unless path.moves == [(.advance,4),(.enter 0,1)] && path.state.regs.read slot == 0 do
    throw (IO.userError "test chain changed the witness")

private def automaticMutants : Test Unit := do
  let some scene := program.findScene? 1003 | throw "missing loop scene"
  let mutate := fun (pc : Nat) (op : Op) =>
    let changed := { scene with stream := Code.flat (scene.code.set! pc ⟨0,op⟩) }
    { program with sceneTable := program.sceneList.map fun sc =>
        if sc.id == scene.id then changed else sc }
  -- Keep the representation identical in the positive and negative controls.
  let flat := mutate 35 (.go 30)
  expect (AutoDag.live flat) "rejected the original live VM"
  let fixture := fun op => {program with entries := #[⟨0,2,.lit 1⟩], sceneTable :=
    [Scene.mk 2 #[] (.flat #[⟨0,.syscom false⟩,⟨1,op⟩,⟨2,.returnmenu⟩])]}
  let stuck := fixture (.menu ⟨.f,1089⟩ #[])
  let some state := replay stuck {} [.enter 0,.advance] | throw "unreachable stuck fixture"
  expect (state.cursor == some ⟨2,1⟩ && !state.syscomEnabled &&
    AutoDag.live (fixture (.dialog ⟨.f,1089⟩)) && !AutoDag.live stuck)
    "accepted an empty menu with interrupts disabled"
  expect (!AutoDag.live (mutate 35 (.jump 555 149)))
    "entered a terminal guard without proving its answer"
  expect (AutoDag.check flat AutoDag.certificate) "rejected the original countdown"
  expect (!(AutoDag.check (mutate 35 (.go 35)) AutoDag.certificate))
    "accepted an automatic self-loop"
  expect (KleeneLoop.Scene1003.check flat) "rejected the original loop"
  expect (!(KleeneLoop.Scene1003.check (mutate 34 (.set ⟨.f,100⟩ (.lit 0)))))
    "accepted a write that breaks first-return stuttering"

  let some region := KleeneLoop.MenuCycles.regions.find? (·.site.scene == 1003)
    | throw "missing retry certificate"
  expect (!KleeneLoop.MenuCycles.certify (mutate 35 (.go 35)) region)
    "accepted a cycle avoiding the feedback menu"
  expect (!KleeneLoop.MenuCycles.certify
    (mutate 34 (.set (f 100) (.bin .add (.read (f 100)) (.lit 1)))) region)
    "accepted an unbounded write in a stuttering loop"

  -- A single edit outside the local certificate returns via the exit at 36.
  let menu := Cursor.mk 1003 31
  let excursion := mutate 36 (.go 31)
  let here : State := { cursor := some menu }
  let some outside := replay excursion here [.choose 0,.advance,.advance]
    | throw "invalid excursion prefix"
  let some back := transition excursion outside .advance | throw "invalid excursion return"
  expect (outside.cursor == some ⟨1003,36⟩ && back.cursor == here.cursor &&
      back.stack == here.stack) "excursion did not exit and return"
  expect (KleeneLoop.MenuCycles.globalCheck flat && KleeneLoop.MenuCycles.certify excursion region)
    "invalid excursion control"
  expect (!KleeneLoop.MenuCycles.globalCheck excursion) "accepted a level-raising return"
  let findings := Verify.menuLoopFindings excursion {} #[] {} {} none #[]
  expect (findings.any fun row => row.id == "condensation" && row.status == "ERROR")
    "accepted a returning excursion through an unchecked instruction"
  let start : State := { cursor := some ⟨1003,30⟩ }
  match Verify.advanceUntil program start menu with
  | .ok s => expect (s.cursor == some menu) "lost the final boundary after return"
  | .error _ => throw "rejected the original automatic save segment"
  match Verify.advanceUntil (mutate 30 (.go 30)) start menu with
  | .error ("EVIDENCE_GAP",_) => pure ()
  | _ => throw "failed to flag a cyclic save segment"
  let bypass := fun p => ArmExclusion.excludes p menu ⟨1003,33⟩ { cursor := some menu } 1
  expect (bypass program) "lost a certified dispatch bypass"
  expect (!(bypass (mutate 32 (.go 32)))) "accepted a cyclic dispatch"

/-- Both arms call the same deep helper chain. Only one continuation
retries. A recursive call without a base case cannot reach either one. -/
private def retrySummaries : Test Unit := do
  let test := fun n => Op.test (.bin .eq (.read (f 0)) (.lit n))
  let menu := Scene.mk 1 #[] (.flat #[
    ⟨1,.menu (f 0) #[⟨2,none⟩,⟨3,none⟩]⟩,⟨4,test 0 4⟩,
    ⟨5,.call 2 0⟩,⟨6,.go 0⟩,⟨7,test 1 7⟩,⟨8,.call 2 0⟩,⟨9,.ret⟩,⟨10,.ret⟩])
  let helpers := (List.range 32).map fun i =>
    Scene.mk (i+2) #[] (.flat #[⟨1,.call (i+3) 0⟩,⟨2,.ret⟩])
  let scan := fun last =>
    let leaf := Scene.mk 34 #[] (.flat #[⟨1,last⟩])
    let p := { (default : Program) with sceneTable := menu :: helpers ++ [leaf] }
    (Verify.directLoopSites p).map (·.index)
  expect (scan .ret == #[0]) "deep call lost its matching retry continuation"
  expect (scan (.call 2 0) == #[]) "recursive helper has no finite return"

/-- Execute the real initialization and both returns. On the third
increment the VM must reach the other menu, without a retry. -/
private def counterLoop : Test Unit := do
  let initial ← atSource 1503 1306
  let first ← step (← step initial)
  let retry := fun (s : State) n =>
    (replay program s (.choose 1 :: List.replicate n .advance)).elim (Except.error "illegal retry") Except.ok
  let second ← retry first 8
  let third ← retry second 8
  let exit ← retry third 11
  expect (first.cursor == some ⟨1503,420⟩ && second.cursor == first.cursor &&
    third.cursor == first.cursor && exit.cursor == some ⟨1503,447⟩ &&
    [first,second,third,exit].map KleeneLoop.Scene1503.count == [0,1,2,3])
    "incorrect retry counter or guard"
  let some scene := program.findScene? 1503 | throw "missing counter scene"
  let accepts := fun n =>
    let changed := { scene with stream := Code.flat (scene.code.set! 441
      ⟨1385,.test (.bin .eq (.read (f 800)) (.lit n)) 452⟩) }
    KleeneLoop.Scene1503.check { program with sceneTable := program.sceneList.map fun sc =>
      if sc.id == scene.id then changed else sc }
  expect (accepts 3) "rejected the original counter guard"
  expect (!(accepts 5)) "accepted a guard distinguishing overflow values"

  -- The two retries share phase labels, but not their back edges.
  let some region := KleeneLoop.MenuCycles.regions.find? (·.site == ⟨1503,420⟩)
    | throw "missing second retry component"
  let redirect := fun j =>
    let changed := { scene with stream := Code.flat (scene.code.set! 452 ⟨0,.go j⟩) }
    { program with sceneTable := program.sceneList.map fun sc =>
      if sc.id == scene.id then changed else sc }
  expect (KleeneLoop.MenuCycles.certify (redirect 419) region &&
      !KleeneLoop.MenuCycles.certify (redirect 409) region)
    "accepted a retry jumping to another region's base"

  -- A negative threshold allows arbitrarily many retries from zero.
  -- Replay the first forbidden return and require the production diagnostic.
  let changed := { scene with stream := Code.flat (scene.code.set! 394
    ⟨0,.test (.bin .eq (.read (f 800)) (.lit (-1))) 409⟩) }
  let mutant := { program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == scene.id then changed else sc }
  let start : State := {cursor := some ⟨1503,385⟩}
  let tape := (List.replicate 3 (Action.choose 1 :: List.replicate 8 .advance)).flatten
  let some returned := replay mutant start tape | throw "invalid retry mutant"
  expect (returned.cursor == start.cursor && KleeneLoop.Scene1503.count returned == 3)
    "the mutant did not actually bypass the threshold"
  let rows := Verify.menuLoopFindings mutant {} #[] {} {} none #[]
  expect (rows.any fun row => row.id == "1503@385" && row.status == "ERROR")
    "menu loop verification accepted the unbounded retry"

open Clannad.Verify.Planner in
private def plannerEntryTests : Test Unit := do
  let gate := fun i => (⟨"clear", none, none, none, some i, some true, none⟩ : Gate)
  let gates := (GlobalInvariants.schoolClearFlags.map gate).toArray
  let audit := fun gs =>
    let root : Node := {(default : Node) with id := "root", gates := some gs}
    auditAfterRoot (({} : Nodes).insert root.id root) root.id {}
  expect (audit (gates.reverse.push (gate 1))).isEmpty "entry gate depends on order or multiplicity"
  for bad in #[gates.pop, gates.push (gate 45), gates.set! 0 {gate 1 with «matches» := some false},
               gates.set! 0 (gate 2)] do
    expect ((audit bad)["entry/root"]?.any (·.status == "ERROR")) "accepted invalid title gates"
  -- A forged inventory has the flags but has not passed through title promotion.
  let forged : State := {regs := GlobalInvariants.schoolClearFlags.map fun i => (⟨.g,i⟩,1)}
  expect ((transition program forged (.enter 1)).isNone &&
    (transition program (title program forged) (.enter 1)).isSome) "title promotion boundary"

open Clannad.Verify.Planner in
private def plannerDispatchTests : Test Unit := do
  -- The actual True End test, with independently bound arm names and no traces.
  let pos : Cursor := ⟨6801,2104⟩
  -- One cursor, two stages. The gate itself is unchanged in all mutants.
  let marker : CardSite := {id := "seen",site := {cursor := pos}}
  let state : State := {cursor := some pos}
  let log := fun k => Verify.FormulaTruth.collect (Verify.FormulaTruth.earlier [marker] k)
    state .advance {} {}
  let f := Guide.ConditionFormula.observed ⟨"ch","seen"⟩
  let atom : Dispatch.Atom := ⟨⟨"seen",false,["seen"]⟩,"seen","seen",false⟩
  let nodes : Nodes := Std.HashMap.ofList [("seen",{(default : Node) with id := "seen", seen := some true})]
  let fold := fun (xs : List Verify.ReplayEvent) => xs.foldl (Dispatch.replay nodes {}) {}
  let mark := Verify.ReplayEvent.cards "ch" #["seen"] 1
  let before := fold [mark]
  expect (Dispatch.faithful [atom] before f (log 1) &&
    !Dispatch.faithful [atom] before f (log 0) &&
    !Dispatch.faithful [atom] (fold []) f (log 1)) "same-cursor stage leak or missing earlier observation"
  let saved := {atom with field := {atom.field with school := true}}
  let loaded := (((log 1).transfer true).onEnter).transfer false
  let reset := fold [mark,.transfer true,.enter [],.transfer false]
  let stale := fold [mark,.transfer true,.transfer false]
  expect (Dispatch.faithful [saved] reset f loaded && reset.current.isEmpty &&
    !Dispatch.faithful [atom] stale f {} && !Dispatch.faithful [saved] (fold [mark,.enter []]) f loaded)
    "forgotten current reset or incorrect saved bank"
  expect (Dispatch.writes nodes {} [atom.field] &&
    !Dispatch.writes nodes (Std.HashMap.ofList [("alias","seen","other")]) [atom.field])
    "out-of-domain writer on an unvisited variant"
  -- Two different answers to a retry, but the same missing prerequisite.
  -- Losing the entire key, inventing a winner or changing the threshold
  -- must not be justified by an unrelated losing attempt.
  let choice := fun (id key : String) => Dispatch.Atom.mk ⟨key,false,["a","b","c"]⟩ id id true
  let answers := [choice "a" "q",choice "b" "q",choice "c" "other"]
  let ref := fun id => Guide.ConditionFormula.picked ⟨"ch",id⟩
  let attempts := Guide.ConditionFormula.all #[.atLeast 2 #[ref "a",ref "b"],ref "c"]
  let hits := (["a","b"] : List String).foldl (fun (h : Verify.FormulaEvents) id =>
    h.record {id,site := {cursor := pos,action := some (.choose 0)}}) {}
  let last : Frame := {current := Std.HashMap.ofList [("q","b")]}
  expect (!Dispatch.faithful answers last attempts hits &&
    Dispatch.compatibleLog answers last attempts hits &&
    !Dispatch.compatibleLog answers {} attempts hits &&
    !Dispatch.compatibleLog answers {current := last.current.insert "other" "c"} attempts hits &&
    !Dispatch.compatibleLog answers last (.atLeast 2 #[ref "a",ref "b"]) hits)
    "retry certificate ignored a missing writer, invented answer or changed result"
  let expr := Expr.bin .eq (.read ⟨.g,0⟩) (.lit 13)
  let site : Observation := {cursor := pos}
  let c : Verify.Catalog := {conditionTests := Std.HashMap.ofList [("fork",#[(site,expr)])]}
  let c := (c.add "full" {site with branch := some (expr,true)}).add
    "short" {site with branch := some (expr,false)}
  let forks := Std.HashMap.ofList [("fork",#["short","full"])]
  let gate := fun n b => (⟨"progress",none,none,none,none,some b,
    some {kind := "orbs", exact := some n}⟩ : Gate)
  let audit := fun p gs child =>
    let root : Node := {(default : Node) with id := "fork", edges := #[
      {(default : Edge) with to := "full", gates := gs}, {(default : Edge) with to := "short", gates := some #[gate 13 false]}]}
    let nodes : Nodes := Std.HashMap.ofList [("fork",root),
      ("full",{root with gates := child, id := "full", edges := #[]}),
      ("short",{root with id := "short", edges := #[]})]
    auditProgressForks p c forks nodes {}
  let good := some #[gate 13 true]
  expect (audit program good none).isEmpty "rejected the True End partition"
  let rejects := fun (rows : Results) => rows["dispatch/fork"]?.any (·.status == "ERROR")
  for bad in #[none, some #[gate 13 false], some #[gate 12 true]] do
    expect (rejects (audit program bad none)) "accepted a missing, inverted or shifted orb gate"
  let extra : Gate := ⟨"clear",none,none,none,some 43,some false,none⟩
  expect (rejects (audit program good (some #[extra]))) "missed a hidden destination dependency"
  let some scene := program.findScene? pos.scene | throw "missing True End test scene"
  let changed := {scene with stream := Code.flat (scene.code.set! pos.pc
    ⟨5055,.test (.bin .eq (.read ⟨.g,0⟩) (.lit 12)) 2106⟩)}
  let mutant := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == pos.scene then changed else sc}
  expect (rejects (audit mutant good none)) "accepted a stale certificate after a VM guard change"

open Clannad.Verify.Planner in
private def plannerChainTests : Test Unit := do
  -- One positive conjunction, three alternative reasons to skip the wish.
  let pos : Cursor := ⟨6429,117⟩
  let last : Cursor := ⟨6429,144⟩
  let some (.test a _) := (program.fetch pos).map Instr.op | throw "missing wish prerequisites"
  let some (.test b _) := (program.fetch last).map Instr.op | throw "missing wish counter"
  let c : Verify.Catalog := {conditionTests := Std.HashMap.ofList [("wish",#[({cursor := pos},a)])]}
  let c := (c.add "spend" {cursor := last,branch := some (b,true)}).add
    "skip" {cursor := last,branch := some (b,false)}
  let c := c.add "skip" {cursor := pos,branch := some (a,false)}
  let flag := fun i v => (⟨"clear",none,none,none,some i,some v,none⟩ : Gate)
  let orbs := fun n v => (⟨"progress",none,none,none,none,some v,
    some {kind := "orbs",minimum := some n}⟩ : Gate)
  let gates := #[flag 2 true,flag 32 false,orbs 1 true]
  let skip := #[flag 2 false,flag 32 true,orbs 1 false]
  let audit := fun p gs (neg : Array Gate) =>
    let paths := neg.map fun g => {(default : Edge) with to := "skip", gates := some #[g]}
    let edges := paths.push {(default : Edge) with to := "spend", gates := some gs}
    let leaf := fun id => {(default : Node) with id}
    let nodes := Std.HashMap.ofList [("wish",{leaf "wish" with edges}),
      ("spend",leaf "spend"),("skip",leaf "skip")]
    auditProgressForks p c (Std.HashMap.ofList [("wish",#["skip","spend"])]) nodes {}
  let rejects := fun (rows : Results) => rows["dispatch/wish"]?.any (·.status == "ERROR")
  expect (audit program gates skip).isEmpty "rejected valid short-circuit dispatch"
  for bad in #[gates.pop,gates.set! 1 (flag 32 true),gates.set! 2 (orbs 2 true),
               gates.push (flag 43 false)] do
    expect (rejects (audit program bad skip)) "accepted a forged wish prerequisite"
  expect (rejects (audit program gates skip.pop)) "accepted missing zero-orb fallback"
  let some scene := program.findScene? pos.scene | throw "missing wish scene"
  -- Retain the packed narration so only the second guard changes.
  let rec shift : Code → Nat → Code
    | .flat rows, i => .flat (rows.set! i ⟨400,.test (.bin .gt (.read ⟨.g,0⟩) (.lit 1)) 169⟩)
    | .branch n l r, i =>
      if i < n then .branch n (shift l i) r else .branch n l (shift r (i-n))
    | code, _ => code
  let changed := {scene with stream := shift scene.stream last.pc}
  let mutant := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == pos.scene then changed else sc}
  let state : State := {cursor := some pos, regs := [(⟨.g,2⟩,1),(⟨.g,0⟩,1)]}
  let run := fun p => (replay p state (List.replicate 28 .advance)).bind (·.cursor)
  expect (run program == some ⟨6429,145⟩ && run mutant == some ⟨6429,169⟩ &&
    rejects (audit mutant gates skip)) "missed changed second VM guard"

open Clannad.Verify.Planner in
private def plannerEffectTests : Test Unit := do
  let ending : Guide.Node := {(default : Guide.Node) with id := "end", endingKind := some .good}
  let ch : Guide.Section := {(default : Guide.Section) with
    sectionId := "test", nodes := #[ending]
    clearAwards := some #[⟨"seen2514.ss",2667,3,"gain"⟩,⟨"seen6429.ss",413,32,"wish"⟩]}
  let c : Verify.Catalog := {sectionsByNode := Std.HashMap.ofList [("gain","test"),("wish","test")]}
  let c := ((c.add "gain" {cursor := ⟨2514,1189⟩}).add "wish" {cursor := ⟨6429,151⟩}).add
    "end" {cursor := ⟨6514,340⟩}
  let node := fun id effect => {(default : Node) with id, award := effect}
  let gain := node "gain" (some ⟨3,1⟩)
  let wish := node "wish" (some ⟨32,-1⟩)
  let grant := node "end" (some ⟨1,0⟩)
  let nodes := #[gain,wish,grant]
  let byId := fun (ns : Array Node) => Std.HashMap.ofList (ns.toList.map fun n => (n.id,n))
  let endings := #[("end",1)]
  expect (auditEffects program c #[ch] (byId nodes) (Std.HashMap.ofList endings.toList) {}).isEmpty
    "rejected valid persistent effects"
  let rejects := fun p ns id =>
    let prep : PreparedCorpus := {(default : PreparedCorpus) with program := p, book := #[ch], catalog := c, db := {}}
    let g : Export := {(default : Export) with nodes := ns, endings}
    (evaluatePure prep g .observation).any fun row => row.id == id && row.status == "ERROR"
  for effect in #[none,some (Award.mk 3 (-1)),some ⟨4,1⟩] do
    expect (rejects program (nodes.set! 0 (node "gain" effect)) "award/gain") "bad first clear"
  expect (rejects program (nodes.set! 1 (node "wish" (some ⟨32,1⟩))) "award/wish") "wrong wish sign"
  expect (rejects program (nodes.set! 2 (node "end" (some ⟨1,1⟩))) "clear/end") "orb on clear-only grant"
  expect (rejects program (nodes.push (node "extra" gain.award)) "award/extra") "spurious grant"
  -- Corrupt only the achievement arm: the gain itself still appears correct.
  let some scene := program.findScene? 2514 | throw "missing award scene"
  let changed := {scene with stream := Code.flat (scene.code.set! 1185 ⟨0,.set ⟨.g,7⟩ (.lit 1)⟩)}
  let mutant := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == scene.id then changed else sc}
  let some t := replay mutant {cursor := some ⟨2514,1182⟩} (List.replicate 7 .advance)
    | throw "mutated award failed to execute"
  expect (t.regs.read ⟨.g,0⟩ == 1 && t.regs.read ⟨.g,7⟩ == 1 && rejects mutant nodes "award/gain")
    "accepted a hidden progress write in the award block"

open Verify.EventNecessity in
private def necessityTests : Test Unit := do
  -- The first menu has unknown scope. Both sides of the subsequent
  -- persistent test lead through a helper whose only live PC is on
  -- the stack. The second menu's first answer is required for the goal.
  let k : Slot := ⟨.f,1089⟩
  let guard := Expr.read ⟨.g,7⟩
  let opts : Array Choice := #[⟨1,none⟩,⟨2,none⟩]
  let make := fun (branch : Op) => Program.mk [
    Scene.mk 1 #[] (.flat #[⟨0,.nar none⟩,⟨1,.menu k (opts.take 1)⟩,⟨2,.test guard 4⟩,
      ⟨3,.go 5⟩,⟨4,branch⟩,⟨5,.call 2 0⟩,⟨6,.menu k opts⟩,
      ⟨7,.test (.bin .eq (.read k) (.lit 0)) 9⟩,⟨8,.returnmenu⟩,⟨9,.returnmenu⟩]),
    Scene.mk 2 #[] (.flat #[⟨10,.ret⟩])] #[⟨0,1,.lit 1⟩] ⟨.g,1007⟩ #[] #[]
  let p := make (.syscom true)
  let graph := Solver.buildGraph p #[]
  let goal := graph.vertex ⟨1,8⟩
  let live := predecessors graph #[goal]
  let early : Observation := {cursor := ⟨1,1⟩,action := some (.choose 0),scope := some (guard,true)}
  let required : Observation := {cursor := ⟨1,6⟩,action := some (.choose 0)}
  let q : Query := {steps := #[#[early,required]], keys := [1089], ifVisited := true}
  let some fs := candidate p graph #[goal] q live | throw "missing exclusion certificate"
  let valid := checkExclusion p graph #[goal] q live
  expect (valid fs) "valid exclusion certificate rejected"
  for pos in [Cursor.mk 1 0,⟨1,3⟩,⟨1,4⟩,⟨2,0⟩] do
    let some f := fs.toList.find? (·.pc == graph.vertex pos) | throw s!"missing frame {repr pos}"
    expect (!valid (fs.erase f)) s!"accepted missing entry or successor at {repr pos}"
  let fake := live.set! (graph.vertex ⟨1,5⟩) false
  expect (!checkLive p graph #[goal] fake && !checkExclusion p graph #[goal] q fake fs)
    "a dead call hid its live continuation"
  expect (!valid (fs.insert {pc := goal, regs := #[none], visited := true}))
    "unsafe goal inside exclusion invariant"
  let certain := {q with steps := #[#[{early with scope := none},required]]}
  let some short := candidate p graph #[goal] certain live | throw "missing short proof"
  expect (checkExclusion p graph #[goal] certain live short && !valid short)
    "unknown scope discharged a step"
  let bypass := {q with bypass := #[early]}
  expect (!checkExclusion p graph #[goal] bypass live short)
    "unknown scope discharged a bypass"
  let node := {(default : Guide.Node) with id := "needed"}
  let catalog : Verify.Catalog := {nodes := .ofList [(node.id,node)], goals := .ofList [(node.id,#[required])]}
  let certifies := fun vm (g : Solver.Graph) =>
    requiresSequence vm g catalog #[node.id] #[g.vertex ⟨1,8⟩] false #[[]]
  let bad := make (.go 8)
  expect (certifies p graph && !certifies bad graph && !certifies bad (Solver.buildGraph bad #[]))
    "a stale graph or a fresh search certified a bypass to the goal"

open Clannad.Verify in
private def hiddenOutcomeTests (book : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog program book table)
  let idx := tags program book c table
  let check := fun p sections menus lights => do
    let (_,_,rows) ← downstream p (Solver.buildGraph p #[]) c sections menus idx {} false (!lights) lights
    pure rows
  let valid ← check program book table false
  for (kind,count) in [("partner",10),("hiddenOutcome",4),("hiddenMenu",table.hidden.foldl
      (fun n m => n + m.choices.size) 0)] do
    IO.ofExcept (expect ((valid.filter fun r => r.kind == kind && r.status == "EVIDENCE_GAP").size == count)
      s!"missing empty-corpus {kind} gaps")
  let wish ← check program book {} true
  IO.ofExcept (expect (wish.size == 5 && wish.all (·.status == "EVIDENCE_GAP")) "light gaps")
  let reject := fun p sections menus kind key => do
    let rows ← check p sections menus (kind == "hiddenOutcome")
    IO.ofExcept (expect (rows.any fun r => r.kind == kind && r.status == "ERROR" && r.id.startsWith key)
      s!"accepted empty-corpus mutant {kind} {key}")
  let mutate := fun (sid pc : Nat) (op : Op) =>
    {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != sid then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
  let roster : Guide.Menus := {bindings := table.bindings.filter (·.variants.isSome)}
  reject program book {roster with bindings := roster.bindings.map fun m =>
    {m with variants := m.variants.map (·.pop)}} "partner" "6430:4376"
  reject (mutate 6430 2111 (.jump 6501 0)) book roster "partner" "6430:4376"
  for sid in [6429,6729] do
    let cut := book.map fun ch =>
      {ch with lightOutcomes := ch.lightOutcomes.map (fun bs => bs.filter (·.scene != sid))}
    reject program cut {} "hiddenOutcome" s!"{sid}/"
  for (sid,pc,k) in [(6428,1416,Slot.mk .f 26),(6429,150,⟨.g,32⟩),(6429,151,⟨.g,0⟩),
      (6429,200,⟨.f,29⟩),(6729,114,⟨.g,0⟩),(6729,166,⟨.f,29⟩)] do
    reject (mutate sid pc (.set k (.lit 0))) book {} "hiddenOutcome" (if sid == 6729 then "6729/" else "6429/")
  -- The same arms still arrive, but their difference is now read after the join.
  let changed := mutate 424 340 (.test (.bin .eq (.read ⟨.f,816⟩) (.lit 0)) 357)
  let j :: _ := HiddenOutcome.joins | throw (IO.userError "missing join")
  IO.ofExcept (expect (HiddenOutcome.arms changed j) "changed the pre-join segment")
  reject changed book {bindings := table.bindings.filter (·.scriptMenuId == "0424:249")} "hiddenMenu" "0424:249"

open Verify in
private def choiceHistoryTests : IO Unit := do
  let answer : Slot := ⟨.f,0⟩
  let flag : Slot := ⟨.f,1⟩
  let eq := fun k => Expr.bin .eq (.read k) (.lit 1)
  let make := fun v dst =>
    let scene := Scene.mk 1 #[] (.flat #[
      ⟨1,.menu answer #[⟨1,none⟩,⟨2,none⟩]⟩,
      ⟨2,.test (eq answer) dst⟩, ⟨3,.set flag (.lit v)⟩,
      ⟨4,.test (eq flag) 5⟩, ⟨5,.returnmenu⟩, ⟨6,.returnmenu⟩])
    let bypass := Scene.mk 2 #[] (.flat #[⟨1,.jump 1 3⟩])
    Program.mk [scene,bypass] #[⟨1,1,.lit 1⟩,⟨2,2,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let check := fun (p : Program) (i : Nat) (taken skip bad : Bool) => do
    let card : Guide.Node := {
      id := "arm",kind := "selection",jumps := #[],routeBadges := #[],
      choiceRef := some ⟨"test","pick"⟩,includesSkipped := some skip}
    let ch : Guide.Section := {sectionId := "test",route := "",subgraphs := #[],nodes := #[card],edges := #[]}
    let c : Catalog := {
      sectionsByNode := ({} : Std.HashMap String String).insert "pick" "test"
      goals := ({} : Std.HashMap String (Array Observation))
        |>.insert "pick" #[⟨⟨1,0⟩,some (.choose i),none,none,0⟩]
        |>.insert "arm" #[⟨⟨1,3⟩,none,some (eq flag,taken),none,0⟩] }
    let rows ← historyFindings p c #[ch] {} {}
    let status := if bad then "ERROR" else "EVIDENCE_GAP"
    for kind in (if skip then ["choiceRef","includesSkipped"] else ["choiceRef"]) do
      unless rows.any (fun r => r.kind == kind && r.id == "arm" && r.status == status) do
        throw (IO.userError s!"empty history: expected {status} on {kind} for {i}/{taken}/{skip}")
  let p := make 1 3
  check p 1 true false false
  check p 0 false true false
  check p 0 true false true
  check p 1 false false true
  check p 0 false false true
  check p 1 true true true
  check (make 0 3) 0 false true true
  check (make 1 2) 1 true false true

open Verify in
private def scopedHistoryTests (book : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog program book table)
  let check := fun (p : Program) (n : Guide.Node) (status : String) => do
    let ch : Guide.Section := {
      sectionId := c.sectionsByNode[n.id]!, route := "",
      subgraphs := #[], nodes := #[n], edges := #[]}
    let rows ← historyFindings p c #[ch] {} {}
    let kind := if n.choiceRef.isSome then "choiceRef" else "conditionRef"
    unless rows.any (fun r => r.kind == kind && r.id == n.id && r.status == status) do
      throw (IO.userError s!"expected empty history {status} for {n.id}")
  -- Force the flag at only the second physical anchor, erase a three-way assignment,
  -- break an indirect predicate, and corrupt each direction of the archive.
  for (id,sid,pc,op) in ([
      ("fuuko_1610",6424,22,Op.set ⟨.f,126⟩ (.lit 0)),
      ("tomoyo_0660",5418,139,.set ⟨.f,500⟩ (.lit 0)),
      ("gunfight_0230",425,504,.set ⟨.f,842⟩ (.lit 0)),
      ("after_story_0660",422,527,.set ⟨.f,613⟩ (.lit 0)),
      ("apr19_0370",419,0,.set ⟨.f,405⟩ (.lit 1)),
      ("gunfight_0400",426,0,.set ⟨.f,844⟩ (.lit 1)),
      ("nagisa_1250",6428,1400,Op.set ⟨.f,26⟩ (.lit 1)),
      ("apr24_0290",423,118,.set ⟨.f,813⟩ (.lit 0)),
      ("apr23_0220",3422,450,.set ⟨.f,305⟩ (.lit 0)),
      ("after_story_0570",6514,356,.set ⟨.g,56⟩ (.lit 0)),
      ("after_story_0570",6800,5,.set ⟨.f,601⟩ (.read ⟨.g,55⟩))] :
      List (String × Nat × Nat × Op)) do
    let n := c.nodes[id]!
    check program n "EVIDENCE_GAP"
    let changed := {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id != sid then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}}
    check changed n "ERROR"
  -- One live variant must not mask an invalid second option index.
  let ref := c.nodes["fuuko_1610"]!.choiceRef.get!
  let opts := c.goals[ref.nodeId]!
  let broken := opts.set! 1 {opts[1]! with action := some (.choose 99)}
  let changed := {c with goals := c.goals.insert ref.nodeId broken}
  unless (commentOptionFinding program c {} "test" ref).status == "EVIDENCE_GAP" &&
      (commentOptionFinding program changed {} "test" ref).status == "ERROR" do
    throw (IO.userError "comment choice lost a physical anchor")
  -- A later non-granting answer must not erase the first exclusion.
  let last := c.nodes["fuuko_1670"]!
  check program last "EVIDENCE_GAP"
  check program {last with unlessChoice := last.unlessChoice.map (fun ex => ⟨ex.refs.extract 1 2⟩)} "ERROR"
  let n := c.nodes["tomoyo_0710"]!
  check program n "EVIDENCE_GAP"
  check program {n with unlessChoice := none} "ERROR"

open Verify Verify.Planner in
/-- The engine job runs before planner export. Build the physical skill
fixture independently from the guide columns, including every alternative
answer and the seen-only outcome of the exit menu. -/
private def masteryTests (prep : PreparedCorpus) : IO Unit := do
  let id := "fuuko_0820"
  let yes := "fuuko_0830"
  let no := "fuuko_0840"
  let seen := "fuuko_0190"
  let some (.all groups) := prep.catalog.nodes[id]!.conditionFormula
    | throw (IO.userError "missing mastery groups")
  let gate := fun (opt : String) (hit : Bool) =>
    let (key,value) := prep.picks[opt]!
    let others := prep.picks.toList.filterMap fun (_,k,v) =>
      if k == key && v != value then some (some v) else none
    let misses := if key == seen then some seen :: others else others
    Gate.mk "history" (some key) (some (if hit then #[some value] else (none::misses).toArray))
      none none none none
  let mut wins : Array (Array String) := #[#[]]
  let mut losses : Array (Array String) := #[]
  for group in groups do
    match group with
    | .picked r =>
      wins := wins.map (·.push r.nodeId)
      losses := losses.push #[r.nodeId]
    | .atLeast 2 attempts =>
      let ids := attempts.map fun a => match a with
        | .picked r => r.nodeId
        | _ => ""
      let mut next := #[]
      for x in ids do
        losses := losses.push (ids.filter (· != x))
        for y in ids do
          if x >= y then continue
          for w in wins do
            if w.all (fun z => prep.picks[z]!.1 != prep.picks[x]!.1 &&
                prep.picks[z]!.1 != prep.picks[y]!.1) then
              next := next.push (w ++ #[x,y])
      wins := next
    | _ => throw (IO.userError "unexpected mastery clause")
  let positive := wins.map fun w => {(default : Edge) with to := yes, gates := some (w.map (gate · true))}
  let negative := losses.map fun w => {(default : Edge) with to := no, gates := some (w.map (gate · false))}
  unless positive.size == 17 && negative.size == 24 do throw (IO.userError "invalid mastery fixture")
  let ctx := {prep with
    forks := Std.HashMap.ofList [(id,#[yes,no])], baseExpected := expect {} (id ++ "/" ++ yes)}
  let check := fun (edges : Array Edge) (bad : Bool) => do
    let src : Node := {(default : Node) with id, edges}
    let nodes := #[src,{src with id := yes,edges := #[]},{src with id := no,edges := #[]},
      {src with id := seen,edges := #[],seen := some true}]
    let rows := evaluatePure ctx {(default : Export) with nodes} .observation
    if !bad then
      let old := ctx.catalog.nodes[id]!
      let changed := {old with conditionFormula := some (.any #[.flag 2,.all groups])}
      let cat := {ctx.catalog with nodes := ctx.catalog.nodes.insert id changed}
      let unsupported := evaluatePure {ctx with catalog := cat} {(default : Export) with nodes} .observation
      unless unsupported.any (fun r => r.id == "dispatch/" ++ id && r.status == "EVIDENCE_GAP") do
        throw (IO.userError "unsupported mixed formula silently accepted")
    unless (rows.any fun r => r.id == "dispatch/" ++ id && r.status == "ERROR") == bad &&
        rows.any (fun r => r.id == id ++ "/" ++ yes && r.status == "EVIDENCE_GAP") do
      throw (IO.userError s!"unexpected empty-corpus mastery result, mutant={bad}")
  check (positive ++ negative) false
  check (positive.pop ++ negative) true
  check (positive ++ negative.pop) true
  let first := positive[0]!
  let weaker := {first with gates := some first.gates.get!.pop}
  check ((positive.set! 0 weaker) ++ negative) true
  -- This failed attempt never appears in any subhistory of a winning set.
  let broken := negative.map fun e => {e with gates := e.gates.map fun gs => gs.map fun g =>
    {g with accepts := g.accepts.map fun vs => vs.filter (· != some "fuuko_0420")}}
  check (positive ++ broken) true
  check ((positive ++ negative).push {first with to := no}) true

open Verify Verify.Planner in
private def sharedSaveTests (c : Catalog) : Test Unit := do
  -- Two legal prefixes reach the very same menu. Only the first register
  -- distinguishes them, and each enables exactly one of the two outcomes.
  let bit : Slot := ⟨.f,0⟩
  let opts : Array Choice := #[⟨0,none⟩,⟨1,none⟩]
  let code : Array Instr := #[⟨0,.menu bit opts⟩,⟨1,.menu ⟨.f,1⟩ opts⟩,
    ⟨2,.test (.read bit) 4⟩,⟨3,.ret⟩,⟨4,.ret⟩]
  let p := {program with
    sceneTable := [Scene.mk 1 #[] (.flat code)]
    entries := #[⟨0,1,.lit 1⟩]}
  let site := fun pc i => #[{cursor := ⟨1,pc⟩,action := some (.choose i) : Observation}]
  let goals := c.goals.insert "apr24_0790" (site 1 0)
    |>.insert "apr24_0800" (site 1 1) |>.insert "apr24_0210" (site 0 1)
    |>.insert "apr24_0220" (site 0 0)
  let cat := {c with goals}
  let dst := fun choice target i pc =>
    (⟨choice,target,default,i,#[{id := target,site := {cursor := ⟨1,pc⟩}}],none,false⟩ : Save.Destination)
  let a := dst "apr24_0790" "fuuko_1700" 0 4
  let b := dst "apr24_0800" "fuuko_1870" 1 3
  let check := fun i ds => Save.shared p cat .steamDefault [(.choose i,1),(.enter 0,1)] ds
    (fun _ _ _ => some ⟨[(.advance,1)],.advance⟩)
  expect (check 0 #[a,{b with sites := a.sites}] && check 1 #[b] && !check 0 #[a,b] && !check 1 #[a,b])
    "two incompatible saves supplied a single recommendation"
  let prior := fun id => {b with path := {b.path with prior := #[id]}}
  expect (check 1 #[prior "apr24_0210"] && !check 1 #[prior "apr24_0220"])
    "a different earlier answer satisfied the save prerequisite"
  -- Entering immediately at the save leaves the preceding menu skipped.
  -- An omitted history field in a hint cannot fill it in.
  let skip := {p with sceneTable := [Scene.mk 1 #[] (.flat (code.set! 0 ⟨0,.go 1⟩))]}
  let run := fun ds => Save.shared skip cat .steamDefault [(.advance,1),(.enter 0,1)] ds
    (fun _ _ _ => some ⟨[(.advance,1)],.advance⟩)
  expect (run #[a] && !run #[{a with path := {a.path with alternatives := #[#["apr24_0220"]]}}])
    "a skipped menu counted as an unknown answer that could be filled in"

open Verify Verify.Planner in
private def plannerPrefixTests (book : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog program book table)
  let prep := preparePure program c #[] table {}
  IO.ofExcept (sharedSaveTests c)
  masteryTests prep
  let rejected : Array Resume := #[
    ⟨"apr15_0290",#[("apr15_0140",some "apr15_0150"),("apr15_0260",some "apr15_0270")],#[],0,#[20],false⟩,
    ⟨"apr22_0630",#[("apr16_0080",some "apr16_0090"),("apr22_0600",none)],#[],0,#[20],false⟩,
    ⟨"tomoyo_0330",#[("tomoyo_0170",some "tomoyo_0180"),("tomoyo_0300",none)],#[],0,#[],false⟩]
  let accepted := {rejected[0]! with
    accepted := true,
    current := #[("apr15_0140",some "apr15_0160"),("apr15_0260",some "apr15_0270")]}
  let check := fun (ctx : PreparedCorpus) (rs : Array Resume) (status : String) => do
    let rows := evaluatePure ctx {(default : Export) with resumes := rs} .observation
    for r in rs do
      unless rows.any (fun row => row.id == resumeId r && row.status == status) do
        throw (IO.userError s!"expected {status} on empty corpus for {resumeId r}")
  let rs := rejected.push accepted
  check prep rs "EVIDENCE_GAP"
  check prep (rs.map fun r => {r with accepted := !r.accepted}) "ERROR"
  -- Force entry to the second menu even after declining the first.
  let changed := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id != 415 then sc else
    {sc with stream := .flat (sc.code.set! 691 {sc.code[691]! with op := .go 696})}}
  check {prep with program := changed} #[rejected[0]!] "ERROR"
  let menu := "after_story_1680"
  let some m := table.bindings.find? (·.parentId == menu) | throw (IO.userError "missing fork")
  let binding : Binding := ⟨m.scriptMenuId,menu,m.choices.map (·.nodeId),m.scope,m.additionalScope,m.dateWrites,m.round⟩
  let f : Fork := ⟨menu,"after_story_1700","after_story_1860","after_story_1690","after_story_1740"⟩
  let fork := fun (ctx : PreparedCorpus) (claim : Fork) (status : String) => do
    let g : Export := {(default : Export) with menus := #[binding]}
    let goals := (g.forks.find? claim.choice).getD {}
    let g := {g with
      forks := g.forks.insert claim.choice
        (goals.insert claim.goal #[⟨none,claim.other,#[claim.target]⟩])}
    let rows := evaluatePure ctx g (.fork claim.id)
    unless rows.any (fun row => row.id == claim.id && row.status == status) do
      throw (IO.userError s!"expected {status} on empty corpus for {claim.id}")
  fork prep f "EVIDENCE_GAP"
  fork prep {f with target := "after_story_1760"} "ERROR"
  fork prep {f with goal := "kotomi_0950"} "ERROR"
  fork prep {f with other := f.choice} "ERROR"
  let broken := table.bindings.map fun k =>
    if k.parentId != menu then k else {k with choices := k.choices.map fun opt => {opt with index := 0}}
  fork {prep with table := {table with bindings := broken}} f "ERROR"
  -- No trace supplies a frame. Check both target gates and a disjunction
  -- compiled into two parallel edges plus its complementary conjunction.
  let gate := fun (key : String) (xs : Array (Option String)) =>
    Gate.mk "history" (some key) (some xs) none none none none
  let checkDispatch := fun (p : Program) (src : Node) (a b : Node) (id status : String) => do
    let pair := src.id ++ "/" ++ a.id
    let ctx := {prep with
      program := p, forks := Std.HashMap.ofList [(src.id,#[a.id,b.id])],
      baseExpected := expect {} pair}
    let rows := evaluatePure ctx {(default : Export) with nodes := #[src,a,b]} .observation
    unless rows.any (fun r => r.id == id && r.status == status) &&
        (status == "ERROR" || !rows.any (fun r => r.status == "ERROR" &&
          (r.id.startsWith "gate/" || r.id.startsWith "pick/" || r.id == "dispatch/" ++ src.id))) do
      throw (IO.userError s!"missing {status} for compiled history {id}")
  let h := gate "apr15_0140" #[some "apr15_0160"]
  let a : Node := {(default : Node) with id := "apr15_0240", gates := some #[h]}
  let b : Node := {(default : Node) with id := "apr15_0250", gates := some #[gate "apr15_0140" #[some "apr15_0150",none]]}
  let src := {(default : Node) with id := "apr15_0230", edges := #[a.id,b.id].map fun to =>
    {(default : Edge) with to}}
  checkDispatch program src a b "apr15_0230/apr15_0240" "EVIDENCE_GAP"
  -- Route the false arm through an extra jump. The VM still tests the
  -- same expression, but its instruction differs from the shipped code.
  let reroute := fun (rewrite : Expr → Nat → Op) =>
    {program with sceneTable := program.sceneList.map fun sc => Id.run do
      if sc.id != 415 then return sc
      let ins := sc.code[691]!
      let .test e dst := ins.op | return sc
      let code := sc.code.set! 691 {ins with op := rewrite e sc.code.size}
      return {sc with stream := .flat (code.push ⟨0,.go dst⟩)}}
  checkDispatch (reroute Op.test) src a b "apr15_0230/apr15_0240" "EVIDENCE_GAP"
  checkDispatch (reroute fun _ dst => .test (.lit 1) dst) src a b "dispatch/apr15_0230" "ERROR"
  checkDispatch (reroute fun e _ => .test e 692) src a b "dispatch/apr15_0230" "ERROR"
  for gs in [none,some #[{h with school := some true}],some #[{h with key := some "apr15_0050"}],
      some #[{h with accepts := some #[none]}]] do
    checkDispatch program src {a with gates := gs} b ("gate/" ++ a.id) "ERROR"
  for pick in [none,some ("apr15_0140","apr15_0150")] do
    let option := {src with id := "apr15_0160",pick,edges := #[]}
    checkDispatch program option a b "pick/apr15_0160" "ERROR"
  let a := {a with id := "apr17_0150",gates := none}
  let b := {b with id := "apr17_0160",gates := none}
  let edge := fun (dest : String) (gs : Array Gate) => {(default : Edge) with to := dest,gates := some gs}
  let edges := #[
    edge a.id #[gate "apr15_0050" #[some "apr15_0060"]],
    edge a.id #[gate "apr16_0260" #[some "apr16_0270"]],
    edge b.id #[gate "apr15_0050" #[some "apr15_0070",none],
      gate "apr16_0260" #[some "apr16_0280",none]]]
  let src := {src with id := "apr17_0140",edges}
  checkDispatch program src a b "apr17_0140/apr17_0150" "EVIDENCE_GAP"
  checkDispatch program {src with edges := edges.eraseIdx! 0} a b "dispatch/apr17_0140" "ERROR"
  let redirect := {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id != 417 then sc else
    {sc with stream := .flat (sc.code.set! 449 {sc.code[449]! with op := .go 501})}}
  checkDispatch redirect src a b "dispatch/apr17_0140" "ERROR"
  -- A partial resume can carry the second answer without its opener.
  -- Dropping the first edge guard would then enable two arms at once.
  let question := "after_story_1140"
  let left : Node := {(default : Node) with id := "after_story_1150", gates := some #[gate "after_story_0820" #[some "after_story_0830"]]}
  let right := {left with
    id := "after_story_1160",
    gates := some #[gate "after_story_0820" #[some "after_story_0840"]]}
  let skip := {left with id := "after_story_1170",gates := none}
  let openGate := some #[gate "after_story_0790" #[some "after_story_0810"]]
  let closed := some #[gate "after_story_0790" #[some "after_story_0800",none]]
  let partialCtx := {prep with forks := Std.HashMap.ofList [(question,#[left.id,right.id,skip.id])]}
  for dropGuard in [false,true] do
    let edges := #[{(default : Edge) with to := left.id, gates := if dropGuard then none else openGate},
      {(default : Edge) with to := right.id, gates := openGate},{(default : Edge) with to := skip.id, gates := closed}]
    let root := {skip with id := question,edges}
    let g := {(default : Export) with nodes := #[root,left,right,skip]}
    let rows := evaluatePure partialCtx g .observation
    unless (rows.any fun r => r.id == "dispatch/" ++ question && r.status == "ERROR") == dropGuard do
      throw (IO.userError "incorrect dispatch on a partial two-question resume")
  -- A valid school observation reads its own restored slot, even if
  -- another room has the same Boolean domain.
  for (id,yes,no,key,flag) in [("after_story_1290","after_story_1300","after_story_1310","nagisa_0520",58),
      ("after_story_1470","after_story_1480","after_story_1490","nagisa_0930",63)] do
    let archivedGate := fun v => some #[{gate key #[v] with school := some true}]
    let src := {skip with id,edges := #[
      {(default : Edge) with to := yes,gates := archivedGate (some key)},
      {(default : Edge) with to := no,gates := archivedGate none}]}
    let nodes := #[src,{skip with id := yes},{skip with id := no},{skip with id := key,seen := some true}]
    let ctx := {prep with forks := Std.HashMap.ofList [(id,#[yes,no])]}
    for i in [flag,flag+1] do
      let r : Guide.SchoolRecord := ⟨key,#[{flags := #[i],value := key}],none⟩
      let g := {(default : Export) with nodes,school := ⟨1,true,#[r]⟩}
      let rows := evaluatePure ctx g .observation
      unless (rows.any fun row => row.id == "dispatch/" ++ id && row.status == "ERROR") == (i != flag) do
        throw (IO.userError s!"incorrect school observation binding at {id}")
  let gains := #[{a with id := "tomoyo_0930"}, {a with id := "nagisa_1330"}]
  let missing := evaluatePure {prep with book} {(default : Export) with nodes := gains} .observation
  for gain in gains do
    unless missing.any (fun r => r.id == "gate/" ++ gain.id && r.status == "ERROR") do
      throw (IO.userError s!"accepted missing light gate at {gain.id}")
  -- Neither a room retry nor a physical menu variant belongs to prep.forks.
  for (id,children) in [("nagisa_0320", #["nagisa_0300","nagisa_0340"]),
      ("apr18_0290", #["apr18_0300","apr18_0310","apr18_0320"])] do
    let root := {src with id,edges := #[{(default : Edge) with to := children[0]!}],pick := prep.picks[id]?}
    let nodes := #[root] ++ children.map fun key => {a with id := key,pick := prep.picks[key]?}
    let rows := evaluatePure prep {(default : Export) with nodes} .observation
    unless rows.any (fun r => r.id == "dispatch/" ++ id && r.status == "ERROR") do
      throw (IO.userError s!"accepted missing menu arms at {id}")

def main (_args : List String) : IO Unit := do
  choiceHistoryTests
  IO.ofExcept necessityTests
  IO.ofExcept plannerEntryTests
  IO.ofExcept plannerDispatchTests
  IO.ofExcept plannerChainTests
  IO.ofExcept plannerEffectTests
  IO.ofExcept forkMutants
  IO.ofExcept blockTests
  IO.ofExcept helperTests
  IO.ofExcept pageTests
  IO.ofExcept sharedReplayTests
  entryBlockTests
  IO.ofExcept automaticMutants
  IO.ofExcept retrySummaries
  IO.ofExcept counterLoop
  guideReloadTest
  tagsCacheKeyTest
  verifyBatchMutationsTest
  Checks.centeredDisplayRegression
  Checks.Compiler.run
  Checks.GraphEvidence.run
  Clannad.Verify.persistentTest
  Checks.checkBatchThreeCorrectness
  Checks.DenseVM.run
  Checks.GlobalInvariants.run
  Checks.Baseball.run
  Checks.YukineCast.run
  Clannad.Verify.diagnosticsTest
  let (sections, table, skipCauses, saveData) ← loadGuide "../data"
  scopedHistoryTests sections table
  plannerPrefixTests sections table
  hiddenOutcomeTests sections table
  let (outcomes,_) ← loadMenuOutcomes "../data/locales" sections table
  IO.ofExcept (menuOutcomeTests outcomes)
  if saveData.achievements.size != 22 then
    throw (IO.userError s!"expected 22 Steam achievements, loaded {saveData.achievements.size}")
  Checks.checkPackedForks
  Checks.checkParallelIndex
  Checks.checkFastStateAndBatchExpand
  Checks.checkSavedSuccessor program sections table
  Checks.checkGraphDuplicateEdgeId program sections table
  Checks.checkTitleFrontier
  Verify.checkSuffixSearchCache
  Verify.checkTitleMenuBypass
  Verify.checkTitleStatePerPlanRetirement
  Verify.checkSharedSuffixCacheAcrossTasks
  Verify.checkTaskTitleStateFlags program sections table
  let (occurrences, physical) ← IO.ofExcept do
    sceneIndexTests
    narrationReplayTests
    titleTests
    controlTests
    nameTests
    endingTests
    let inventory ← guideTests saveData sections table skipCauses
    Checks.checkControlFlow program
    return inventory
  IO.println <| "Passed title, playdata, syscom, calls, names, ending traces and guide mapping. " ++
    s!"Checked {occurrences} guide menu occurrences and coverage of {physical} physical menus."
