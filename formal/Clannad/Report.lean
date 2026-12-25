import Clannad.Verify.Planner
import Clannad.Verify.RouteGuidance
import Clannad.Verify.SaveBindings
import Clannad.Verify.Worklist

namespace Clannad.Verify
open Generated Solver Lean

private def collectRows (jobs : Array (_root_.Task (Except IO.Error (Array Finding)))) : IO (Array Finding) := do
  let mut rows := #[]
  for job in jobs do rows := rows ++ (← IO.wait job >>= IO.ofExcept)
  return rows

def scopedMenus (p : Program) (table : Guide.Menus) (localOnly : Bool) : Array GameMenu := Id.run do
  let physical := gameMenus p
  unless localOnly do return physical
  let mut keys : Std.HashSet String := {}
  for menu in table.bindings do
    keys := keys.insert menu.scriptMenuId
    for v in menu.variants.getD #[] do
      let .ok scene := sceneId menu.scene | continue
      for site in physical do
        if site.cursor.scene == scene && exactOptions site.choices v.choices then
          keys := keys.insert (scriptKey scene site.line)
  for menu in table.hidden do keys := keys.insert menu.scriptMenuId
  return physical.filter fun m => keys.contains (scriptKey m.cursor.scene m.line)

def strategyHiddenKeys (table : Guide.Menus) : Std.HashSet String := Id.run do
  let mut keys : Std.HashSet String := {}
  for m in table.hidden do
    if (sceneId m.scene).toOption == some 6428 then
      for opt in m.choices do keys := keys.insert s!"{m.scriptMenuId}/{opt.index}"
  return keys

/-- A strategy inventory task supplies evidence for several downstream rows. -/
def supportingTaskKeys (strategyMenus : Std.HashSet String) (kind id : String) : List (String × String) :=
  if kind == "hiddenOutcome" && id.startsWith "6429/light/" then
    [("strategyInventory",toString (id.endsWith "/empty"))]
  else if kind == "hiddenMenu" && strategyMenus.contains id then
    [("strategyInventory","true"),("strategyInventory","false")]
  else []

private def reportDiag (d : Discovery) (strategyMenus : Std.HashSet String)
    (kind id : String) : Option SearchDiag :=
  let own := d.diags[(kind,id)]?
  match supportingTaskKeys strategyMenus kind id with
  | [] => own
  | keys => some (keys.foldl (fun diag k => diag.merge (d.diags[k]?.getD {})) (own.getD {}))

def diagNote (diag : SearchDiag) : Option String :=
  if diag.missingGoal then
    some (appendLastError "prepared search goal is missing from the graph" diag.missingGoalReason)
  else if diag.hitPoppedLimit then some "sliced search reached its popped-candidate budget"
  else if diag.hitExpandedLimit then some "sliced search reached its expanded-state budget"
  else if diag.titleFrontierLimited then some "title frontier reached its replay budget"
  else if let some sample := diag.sampleRejection then
    match diag.sampleSource with
    | some "replay/extract" => some s!"candidate replay/extract failed: {sample}"
    | _ => some (appendLastError s!"{diag.checker.getD "checker"} rejected a candidate" (some sample))
  else if diag.checkerRejections > 0 then
    let checker := diag.checker.getD "checker"
    some s!"{checker} rejected {diag.checkerRejections} candidate(s) after {diag.indexedHitsTried} indexed hit(s)"
  else if diag.indexedHitsTried > 0 then
    some s!"{diag.indexedHitsTried} indexed hit(s) produced no checked candidate"
  else none

/-- Collect `(trace, start)` prefix offsets needed by `graphFindings`,
`menuFindingsIO`, and `nodeSkipEvidence` so `checkDomains` replays each needed
trace at most once. -/
private def reportPrefixOffsets (p : Program) (c : Catalog) (chapters : Array Guide.Section)
    (menus : Array GameMenu) (d : Discovery) (opts : VerifyOptions) :
    Std.HashMap Nat (Std.HashSet Nat) := Id.run do
  let mut needed : Std.HashMap Nat (Std.HashSet Nat) := {}
  let addHit := fun (needed : Std.HashMap Nat (Std.HashSet Nat)) (hit : Hit) =>
    if hit.trace < d.db.traces.size then
      needed.alter hit.trace fun s => some ((s.getD {}).insert hit.start)
    else needed
  if opts.includes .menus then
    for m in menus do
      for i in [:m.choices.size] do
        if let some hit := d.db.choiceHits[(m.cursor, i)]? then
          needed := addHit needed hit
  if opts.includes .graph then
    for ch in chapters do
      let declared := Std.HashSet.ofList (ch.edges.toList.map fun e => (e.fromId, e.to))
      for e in ch.edges do
        let key := ch.sectionId ++ "/" ++ e.id
        if !d.proved.contains ("edge", key) then
          for hit in d.db.edgeHits ch.sectionId e.fromId e.to do
            needed := addHit needed hit
      for ((src, dst), hits) in d.db.edges[ch.sectionId]?.getD {} do
        if declared.contains (src, dst) then continue
        let some node := c.nodes[src]? | continue
        if node.kind == "quit" || node.terminal == some true || node.dateRole == some "exit" then continue
        unless c.sectionsByNode[dst]? == some ch.sectionId do continue
        if node.jumps.any (fun j => j.kind == .menuReturn &&
            j.target.sectionId == ch.sectionId && j.target.nodeId == dst) then continue
        for hit in hits do
          needed := addHit needed hit
  if opts.includes .history then
    needed := historySkipOffsets p c chapters d.db d.proved needed
  return needed

private structure DomainPhase1 where
  p : Program
  c : Catalog
  chapters : Array Guide.Section
  table : Guide.Menus
  menus : Array GameMenu
  d : Discovery
  opts : VerifyOptions
  lights : Bool
  prefixJobs : PrefixCacheJobs
  badgesTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  formulaTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  skipCausesTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  persistentTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  saveBindingsTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  promptTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuAvailabilityTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuOutcomeTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuLoopTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  jumpWorkers : Array (_root_.Task (Except IO.Error (Array Finding)))
  choiceJobs : Array (_root_.Task (Except IO.Error ChoiceResults))
  downstreamJobs : Option DownstreamJobs

private structure DomainPhase2 where
  c : Catalog
  chapters : Array Guide.Section
  table : Guide.Menus
  d : Discovery
  opts : VerifyOptions
  lights : Bool
  badgesTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  graphWorkers : Array (_root_.Task (Except IO.Error (Array Finding)))
  historyJobs : Array (_root_.Task (Except IO.Error (Array Finding)))
  formulaTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  skipCausesTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  persistentTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  saveBindingsTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  promptTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuAvailabilityTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuOptionJobs : Array (_root_.Task (Except IO.Error (Array Finding)))
  menuOutcomeTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  menuLoopTask : Option (_root_.Task (Except IO.Error (Array Finding)))
  jumpWorkers : Array (_root_.Task (Except IO.Error (Array Finding)))
  downstreamJobs : Option DownstreamJobs

/-- Launch all domain leaf tasks that do not depend on `TracePrefixCache`,
concurrently with `launchPrefixCache`. Always passes an empty `{}` `Downstream`
cache so the final report is computed from scratch on the finalized corpus. -/
private def launchDomainPhase1 (p : Program) (graph : Graph) (c : Catalog) (book chapters : Array Guide.Section)
    (table : Guide.Menus) (menus : Array GameMenu) (claims : Array PersistentClaim)
    (locale : Array LocaleOutcome) (languages : Array String)
    (d : Discovery) (opts : VerifyOptions) (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) : IO DomainPhase1 := do
  -- Keep all `IO.wait` coordination on the main thread so worker threads in
  -- Lean's fixed-size task pool only run leaf computations and never deadlock.
  let prefixJobs ← launchPrefixCache p d.db (reportPrefixOffsets p c chapters menus d opts)
  let lights := opts.lights book
  let badgesTask ← if opts.includes .badges then
    some <$> IO.asTask (IO.lazyPure fun _ =>
      routeGuidanceFindings p graph c book table d.db opts.sectionId ++
      chapters.flatMap fun ch =>
        badgeFindings ch d.proved ++ commitExclusivityFindings ch d.db ++
          endingExclusionFindings ch d.db ++ optionGroupFindings ch d.proved ++
          eventRoleFindings p graph c ch d.proved)
  else pure none
  let formulaTask ← if opts.includes .history then
    some <$> IO.asTask (IO.lazyPure fun _ =>
      chapters.flatMap fun ch => ch.nodes.flatMap fun n => formulaFindings p c n d.db)
  else pure none
  let skipCausesTask ← if opts.includes .history then
    match skipCauses with
    | some causes =>
      some <$> IO.asTask (IO.lazyPure fun _ =>
        skipCausesFindings p c book chapters causes d.db opts.sectionId.isSome)
    | none => pure none
  else pure none
  let persistentTask ← if opts.includes .persistent then
    some <$> IO.asTask (IO.lazyPure fun _ => persistentFindings p c claims d.db d.proved)
  else pure none
  let saveBindingsTask ← if opts.includes .persistent && opts.sectionId.isNone then
    match saveData with
    | some sd =>
      some <$> IO.asTask (IO.lazyPure fun _ => saveBindingsFindings p c sd d.db)
    | none => pure none
  else pure none
  let promptTask ← if opts.includes .menus then
    some <$> IO.asTask (IO.lazyPure fun _ => promptFindings p table d.db)
  else pure none
  let menuAvailabilityTask ← if opts.includes .menus then
    some <$> IO.asTask (IO.lazyPure fun _ => menuAvailabilityFindings p c table d.db)
  else pure none
  let menuOutcomeTask ← if opts.includes .menus then
    some <$> IO.asTask (IO.lazyPure fun _ => menuOutcomeFindings p table d.db locale languages)
  else pure none
  let menuLoopTask ← if opts.includes .menus then
    some <$> IO.asTask (IO.lazyPure fun _ => menuLoopFindings p c book table d.db opts.sectionId menus)
  else pure none
  let jumpWorkers ← if opts.includes .jumps then
    chapters.mapM fun ch => IO.asTask (IO.lazyPure fun _ => jumpFindings p c ch d.db d.proved ++ commentFindings p c ch d.db)
  else pure #[]
  let choiceJobs ← if opts.includes .history then
    launchChapterChoices p c chapters d.db d.proved
  else pure #[]
  let downstreamJobs ← if opts.includes .menus || lights then
    some <$> launchDownstream p graph c book table d.db (opts.includes .menus) lights {}
  else pure none
  return ⟨p, c, chapters, table, menus, d, opts, lights, prefixJobs, badgesTask, formulaTask,
    skipCausesTask, persistentTask, saveBindingsTask, promptTask, menuAvailabilityTask, menuOutcomeTask, menuLoopTask, jumpWorkers, choiceJobs, downstreamJobs⟩

/-- Join `TracePrefixCache` on the main thread and immediately launch
cache-dependent `graphWorkers` and `menuFindings` shards, then join
`chapterChoices` and launch `chapterHistory` tasks. -/
private def advanceDomainPhase2 (ph1 : DomainPhase1) : IO DomainPhase2 := do
  let cache ← joinPrefixCache ph1.d.db.traces.size ph1.prefixJobs
  let graphWorkers ← if ph1.opts.includes .graph then
    ph1.chapters.mapM fun ch => IO.asTask (IO.lazyPure fun _ => graphFindings ph1.p ph1.c ch ph1.d.db ph1.d.proved cache)
  else pure #[]
  let menuOptionJobs ← if ph1.opts.includes .menus then
    launchMenuFindings ph1.p ph1.menus ph1.d.db cache
  else pure #[]
  let historyJobs ← if ph1.opts.includes .history then do
    let choices ← joinChapterChoices ph1.choiceJobs
    launchChapterHistory ph1.p ph1.c ph1.chapters ph1.d.db ph1.d.proved choices cache
  else pure #[]
  return ⟨ph1.c, ph1.chapters, ph1.table, ph1.d, ph1.opts, ph1.lights, ph1.badgesTask,
    graphWorkers, historyJobs, ph1.formulaTask, ph1.skipCausesTask, ph1.persistentTask, ph1.saveBindingsTask, ph1.promptTask,
    ph1.menuAvailabilityTask, menuOptionJobs, ph1.menuOutcomeTask, ph1.menuLoopTask, ph1.jumpWorkers, ph1.downstreamJobs⟩

/-- Join all remaining domain leaf tasks on the main thread in deterministic
report order and annotate `EVIDENCE_GAP` diagnostics. -/
private def joinDomains (ph2 : DomainPhase2) : IO Report := do
  let hiddenRows ← match ph2.downstreamJobs with
    | some jobs => do
      let (_,_,rows) ← joinDownstream jobs
      pure rows
    | none => pure #[]
  let mut rows := #[]
  if let some task := ph2.badgesTask then
    rows := rows ++ (← IO.wait task >>= IO.ofExcept)
  if ph2.opts.includes .graph then
    let edges ← collectRows ph2.graphWorkers
    rows := rows ++ edges ++ presentationFindings ph2.c ph2.chapters edges ph2.opts.sectionId.isSome
  if ph2.opts.includes .history then
    rows := rows ++ (← joinChapterHistory ph2.historyJobs)
    if let some task := ph2.formulaTask then
      rows := rows ++ (← IO.wait task >>= IO.ofExcept)
    if let some task := ph2.skipCausesTask then
      rows := rows ++ (← IO.wait task >>= IO.ofExcept)
  if let some task := ph2.persistentTask then
    rows := rows ++ (← IO.wait task >>= IO.ofExcept)
    if let some sbTask := ph2.saveBindingsTask then
      rows := rows ++ (← IO.wait sbTask >>= IO.ofExcept)
    if ph2.lights then
      rows := rows ++ hiddenRows.filter (·.kind == "hiddenOutcome")
  if ph2.opts.includes .menus then
    let promptRows ← match ph2.promptTask with | some t => IO.wait t >>= IO.ofExcept | none => pure #[]
    let availabilityRows ← match ph2.menuAvailabilityTask with | some t => IO.wait t >>= IO.ofExcept | none => pure #[]
    let menuOptionRows ← joinMenuFindings ph2.menuOptionJobs
    let outcomeRows ← match ph2.menuOutcomeTask with | some t => IO.wait t >>= IO.ofExcept | none => pure #[]
    let loopRows ← match ph2.menuLoopTask with | some t => IO.wait t >>= IO.ofExcept | none => pure #[]
    rows := rows ++ promptRows ++ availabilityRows ++ menuOptionRows ++ outcomeRows ++ loopRows ++
      hiddenRows.filter (·.kind != "hiddenOutcome")
  if ph2.opts.includes .jumps then
    rows := rows ++ (← collectRows ph2.jumpWorkers)
  let strategyMenus := strategyHiddenKeys ph2.table
  return ⟨rows.map fun f =>
    if f.status == "EVIDENCE_GAP" then
      match reportDiag ph2.d strategyMenus f.kind f.id with
      | some diag =>
        match diagNote diag with
        | some note => {f with message := s!"{f.message} ({note})"}
        | none => f
      | none => f
    else f⟩

/-- The report is always computed from the final corpus, never from a discovery
or expansion-time `Downstream` cache. Reusing that cache would let a group,
strategy or light outcome checked on an earlier snapshot keep a `PASS` that the
final traces no longer support. `--corpus` and live runs share this path. -/
private def checkDomains (p : Program) (graph : Graph) (c : Catalog) (book chapters : Array Guide.Section)
    (table : Guide.Menus) (menus : Array GameMenu) (claims : Array PersistentClaim)
    (locale : Array LocaleOutcome) (languages : Array String)
    (d : Discovery) (opts : VerifyOptions) (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) : IO Report := do
  let ph1 ← launchDomainPhase1 p graph c book chapters table menus claims locale languages d opts skipCauses saveData
  let ph2 ← advanceDomainPhase2 ph1
  joinDomains ph2

/-- Resolve existing components through `realPath`, then keep appending the
not-yet-created suffix. `..` and `.` are resolved by walking to the existing
ancestor, so `./x`, `sub/../x` and a symlinked parent all reach one identity. -/
private partial def canonicalPath (file : System.FilePath) : IO System.FilePath := do
  if ← file.pathExists then return ← IO.FS.realPath file
  let cwd ← IO.currentDir
  let absolute := if file.isAbsolute then file else cwd / file
  if ← absolute.pathExists then return ← IO.FS.realPath absolute
  match absolute.fileName with
  | some name =>
    let parent := absolute.parent.getD cwd
    let parent ← canonicalPath parent
    return (parent / name).normalize
  | none =>
    match absolute.parent with
    | some parent =>
      let parent ← canonicalPath parent
      if absolute.toString.endsWith ".." then
        return (parent.parent.getD parent).normalize
      else
        return parent.normalize
    | none => return absolute.normalize

private def pathIdentity (file : System.FilePath) : IO String := do
  let text := (← canonicalPath file).normalize.toString
  return if System.Platform.isWindows then text.toLower else text

/-- Reject a report path that would overwrite an input or output corpus. The
comparison is case-insensitive on Windows and runs before anything is written. -/
def validateOutputPaths (opts : VerifyOptions) : IO Unit := do
  IO.ofExcept opts.checkCorpusModes
  let some name := opts.output | return
  let output ← pathIdentity (System.FilePath.mk name)
  for file in [opts.corpus, opts.saveCorpus].filterMap id do
    if (← pathIdentity file) == output then
      throw (IO.userError "choose distinct files for the corpus and the JSON report")

private def indexedDiags (counts : Std.HashMap (String × String) SearchDiag)
    (base : Std.HashMap (String × String) SearchDiag := {}) :=
  counts.fold (fun diags key count =>
    diags.insert key ((diags[key]?.getD {}).merge count)) base

private def elapsedMs (startNanos endNanos : Nat) : Nat :=
  (endNanos - startNanos) / 1000000

private def timeIO {α : Type} (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let result ← act
  let t1 ← IO.monoNanosNow
  return (result, elapsedMs t0 t1)

/-- Compute the open `(kind, id)` `EVIDENCE_GAP` rows on a live snapshot from
`proved`, `expand`'s `Downstream` rows, and lightweight domain checks. Never
used to construct the final `Report`. -/
def openGaps (p : Program) (graph : Graph) (c : Catalog) (book chapters : Array Guide.Section)
    (table : Guide.Menus) (menus : Array GameMenu) (claims : Array PersistentClaim)
    (locale : Array LocaleOutcome) (languages : Array String) (db : Corpus)
    (proved : Proved) (downstreamRows : Array Finding) (opts : VerifyOptions)
    (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) :
    IO (Array (String × String)) := do
  let mut jobs : Array (_root_.Task (Except IO.Error (Array (String × String)))) := #[]
  if opts.includes .badges then
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ =>
      (routeGuidanceFindings p graph c book table db opts.sectionId ++ chapters.flatMap fun ch =>
        badgeFindings ch proved ++ commitExclusivityFindings ch db ++
          endingExclusionFindings ch db ++ optionGroupFindings ch proved ++
          eventRoleFindings p graph c ch proved).filterMap fun f =>
        if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none))
  if opts.includes .graph then
    jobs := jobs.push (← IO.asTask do
      let workers ← chapters.mapM fun ch => IO.asTask (IO.lazyPure fun _ => graphOpenGaps p c ch db proved)
      let mut gaps := #[]
      let mut passedEdges : Std.HashSet String := {}
      for worker in workers do
        let (chGaps, chPassed) ← IO.wait worker >>= IO.ofExcept
        gaps := gaps ++ chGaps
        for id in chPassed do passedEdges := passedEdges.insert id
      return gaps ++ presentationOpenGaps c chapters passedEdges opts.sectionId.isSome)
  if opts.includes .history then
    jobs := jobs.push (← IO.asTask (historyOpenGaps p c chapters db proved))
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ =>
      (chapters.flatMap fun ch => ch.nodes.flatMap fun n => formulaFindings p c n db).filterMap fun f =>
        if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none))
    if let some causes := skipCauses then
      jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ =>
        (skipCausesFindings p c book chapters causes db opts.sectionId.isSome).filterMap fun f =>
          if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none))
  let lights := opts.lights book
  if opts.includes .persistent then
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => Id.run do
      let mut gaps := (persistentFindings p c claims db proved).filterMap fun f =>
        if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none
      if opts.sectionId.isNone then
        if let some sd := saveData then
          for f in saveBindingsFindings p c sd db do
            if f.status == "EVIDENCE_GAP" then gaps := gaps.push (f.kind, f.id)
      if lights then
        for f in downstreamRows do
          if f.kind == "hiddenOutcome" && f.status == "EVIDENCE_GAP" then
            gaps := gaps.push (f.kind, f.id)
      return gaps))
  if opts.includes .menus then
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => Id.run do
      let mut gaps := #[]
      for f in promptFindings p table db do
        if f.status == "EVIDENCE_GAP" then gaps := gaps.push (f.kind, f.id)
      for m in menus do
        for i in [:m.choices.size] do
          unless db.choiceHits.contains (m.cursor, i) do
            gaps := gaps.push ("menuOption", s!"{scriptKey m.cursor.scene m.line}/{i}")
      for f in menuOutcomeFindings p table db locale languages do
        if f.status == "EVIDENCE_GAP" then gaps := gaps.push (f.kind, f.id)
      for f in menuLoopFindings p c book table db opts.sectionId menus do
        if f.status == "EVIDENCE_GAP" then gaps := gaps.push (f.kind, f.id)
      for f in menuAvailabilityFindings p c table db do
        if f.status == "EVIDENCE_GAP" then gaps := gaps.push (f.kind, f.id)
      for f in downstreamRows do
        if f.kind != "hiddenOutcome" && f.status == "EVIDENCE_GAP" then
          gaps := gaps.push (f.kind, f.id)
      return gaps))
  if opts.includes .jumps then
    jobs := jobs.push (← IO.asTask do
      let workers ← chapters.mapM fun ch => IO.asTask (IO.lazyPure fun _ => Id.run do
        let mut gaps := (jumpFindings p c ch db proved).filterMap fun f =>
          if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none
        for n in ch.nodes do
          for (gi, g) in (n.comment.bind (·.optionGroups) |>.getD #[]).toList.enum do
            for (ci, choice) in g.choices.toList.enum do
              if (liveOptions p c choice.choiceRef).isOk && !db.optionCards.contains choice.choiceRef.nodeId then
                gaps := gaps.push ("comment.choiceRef", s!"{n.id}/{gi}/{ci}")
        return gaps)
      let mut gaps := #[]
      for worker in workers do gaps := gaps ++ (← IO.wait worker >>= IO.ofExcept)
      return gaps)
  let mut gaps := #[]
  for job in jobs do gaps := gaps ++ (← IO.wait job >>= IO.ofExcept)
  return gaps

@[noinline] private def findNodeChapter (c : Catalog) (chapters : Array Guide.Section)
    (nodeId : String) : Option (Guide.Section × Guide.Node) :=
  match c.sectionsByNode[nodeId]? with
  | none => none
  | some sectionId =>
    match chapters.find? (·.sectionId == sectionId) with
    | none => none
    | some ch =>
      match c.nodes[nodeId]? with
      | none => none
      | some n => some (ch, n)

@[noinline] private def findEdgeById (chapters : Array Guide.Section) (id : String) :
    Option (Guide.Section × Guide.Edge) := Id.run do
  for ch in chapters do
    for e in ch.edges do
      if ch.sectionId ++ "/" ++ e.id == id then return some (ch, e)
  return none

@[noinline] private def findMenuOptionById (menus : Array GameMenu) (id : String) :
    Option (Cursor × Nat) := Id.run do
  for m in menus do
    let keyPrefix := scriptKey m.cursor.scene m.line
    for i in [:m.choices.size] do
      if s!"{keyPrefix}/{i}" == id then return some (m.cursor, i)
  return none

@[noinline] private def findJumpById (chapters : Array Guide.Section) (id : String) :
    Option (Guide.Section × Guide.Node × Guide.Jump) := Id.run do
  for ch in chapters do
    for n in ch.nodes do
      for idx in [:n.jumps.size] do
        if jumpKey n idx == id then return some (ch, n, n.jumps[idx]!)
  return none

@[noinline] private def findCommentChoiceRefById (chapters : Array Guide.Section) (id : String) :
    Option Guide.Ref := Id.run do
  for ch in chapters do
    for n in ch.nodes do
      if let some comment := n.comment then
        if let some groups := comment.optionGroups then
          for gi in [:groups.size] do
            let g := groups[gi]!
            for ci in [:g.choices.size] do
              if s!"{n.id}/{gi}/{ci}" == id then return some g.choices[ci]!.choiceRef
  return none

@[noinline] private def isGapStillOpen (p : Program) (c : Catalog) (chapters : Array Guide.Section)
    (menus : Array GameMenu) (claims : Array PersistentClaim) (db : Corpus) (proved : Proved)
    (lookup : Cursor → Array Path) (downstreamGaps : Std.HashSet (String × String))
    (skipCausesGaps : Thunk (Std.HashSet (String × String)))
    (saveBindingsGaps : Thunk (Std.HashSet (String × String)))
    (commitExclusivityGaps endingExclusionGaps eventRoleGaps guidanceGaps promptGaps menuOutcomeGaps menuLoopGaps :
      Thunk (Std.HashSet String))
    (menuAvailabilityGaps : Thunk (Std.HashSet (String × String)))
    (kind id : String) : Bool :=
  match kind with
  | "badge" => !proved.contains ("badge", id)
  | "commitExclusivity" => commitExclusivityGaps.get.contains id
  | "endingExclusion" => endingExclusionGaps.get.contains id
  | "optionGroup" => !proved.contains ("optionGroup", id)
  | "optionGroupRole" => eventRoleGaps.get.contains id
  | "routeGuidance" => guidanceGaps.get.contains id
  | "cardMapping" => true
  | "edge" =>
    if proved.contains ("edge", id) then false
    else
      match findEdgeById chapters id with
      | some (ch, e) => !(edgeEvidence p c ch db proved e).isOk
      | none => true
  | "endingPresentation" =>
    let declared := chapters.toList.flatMap fun ch => ch.edges.toList.filterMap fun e =>
      if c.nodes[e.to]?.bind (·.presentation) == some id then some (ch, e) else none
    !declared.any fun (ch, e) => (edgeEvidence p c ch db proved e).isOk
  | "choiceRef" =>
    if proved.contains ("choiceRef", id) then false
    else
      match findNodeChapter c chapters id with
      | some (ch, n) => !(nodeChoiceEvidence p c ch lookup proved n).isOk
      | none => true
  | "includesSkipped" =>
    match findNodeChapter c chapters id with
    | some (ch, n) =>
      let explicit := nodeChoiceEvidence p c ch lookup proved n
      let skipped := nodeSkipEvidence p c ch lookup proved n
      (skipFinding p c ch n (explicit.map (·.steps)) (skipped.map (·.steps))).any (·.status == "EVIDENCE_GAP")
    | none => true
  | "conditionRef" =>
    match findNodeChapter c chapters id with
    | some (ch, n) =>
      match n.conditionRef with
      | some ref =>
        let choices := childChoiceEvidence p c ch n lookup proved
        !(conditionEvidence p c ch n ref choices lookup).isOk
      | none => false
    | none => true
  | "conditionFormula" =>
    match c.nodes[id]? with
    | some n => (formulaFindings p c n db).any (·.status == "EVIDENCE_GAP")
    | none => true
  | "skippedOnly" | "skipCause" => skipCausesGaps.get.contains (kind, id)
  | "steamAchievement" | "saveTarget" | "saveEvent" | "saveClear" => saveBindingsGaps.get.contains (kind, id)
  | "persistentOutcome" =>
    if proved.contains ("persistentOutcome", id) then false
    else
      match claims.find? (·.key == id) with
      | some claim => !(persistentEvidence p c db claim).isOk
      | none => true
  | "hiddenOutcome" | "hiddenMenu" | "partner" =>
    downstreamGaps.contains (kind, id)
  | "menuOption" =>
    match findMenuOptionById menus id with
    | some (cursor, i) => (menuChoiceWitness? p db cursor i).isNone
    | none => true
  | "prompt" => promptGaps.get.contains id
  | "menuOutcome" => menuOutcomeGaps.get.contains id
  | "menuLoop" => menuLoopGaps.get.contains id
  | "menuAvailability" | "menuExclusivity" | "nodeAvailability" =>
    menuAvailabilityGaps.get.contains (kind, id)
  | "jump" =>
    if proved.contains ("jump", id) then false
    else
      match findJumpById chapters id with
      | some (ch, n, j) =>
        !(c.goals.contains n.id && c.goals.contains j.target.nodeId && (jumpClaim p c db ch n j).isOk)
      | none => true
  | "comment.choiceRef" =>
    match findCommentChoiceRefById chapters id with
    | some ref => (commentOptionFinding p c db id ref).status == "EVIDENCE_GAP"
    | none => true
  | _ => true

/-- Incrementally re-evaluate only previously open `EVIDENCE_GAP` rows after an
`EntryPass` adds traces. Uses `expand`'s `Downstream` rows only to filter open
`hiddenOutcome`, `hiddenMenu`, and `partner` gaps, never for the final `Report`. -/
def refreshOpenGaps (p : Program) (graph : Graph) (c : Catalog) (book chapters : Array Guide.Section)
    (table : Guide.Menus) (menus : Array GameMenu) (claims : Array PersistentClaim)
    (locale : Array LocaleOutcome) (languages : Array String) (db : Corpus)
    (proved : Proved) (downstreamRows : Array Finding) (opts : VerifyOptions)
    (previous : Array (String × String)) (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) :
    IO (Array (String × String)) := do
  if previous.isEmpty then return #[]
  let downstreamGaps : Std.HashSet (String × String) :=
    Std.HashSet.ofList (downstreamRows.toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none)
  let skipCausesGaps : Thunk (Std.HashSet (String × String)) := Thunk.mk fun _ =>
    match skipCauses with
    | some causes =>
      let rows := skipCausesFindings p c book chapters causes db opts.sectionId.isSome
      Std.HashSet.ofList (rows.toList.filterMap fun f =>
        if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none)
    | none => {}
  let commitExclusivityGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((chapters.flatMap fun ch => commitExclusivityFindings ch db).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let endingExclusionGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((chapters.flatMap fun ch => endingExclusionFindings ch db).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let eventRoleGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((chapters.flatMap fun ch => eventRoleFindings p graph c ch proved).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let guidanceGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((routeGuidanceFindings p graph c book table db opts.sectionId).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let saveBindingsGaps : Thunk (Std.HashSet (String × String)) := Thunk.mk fun _ =>
    if opts.sectionId.isNone then
      match saveData with
      | some sd =>
        let rows := saveBindingsFindings p c sd db
        Std.HashSet.ofList (rows.toList.filterMap fun f =>
          if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none)
      | none => {}
    else {}
  let promptGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((promptFindings p table db).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let menuOutcomeGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((menuOutcomeFindings p table db locale languages).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let menuLoopGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((menuLoopFindings p c book table db opts.sectionId menus).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some f.id else none)
  let menuAvailabilityGaps := Thunk.mk fun _ =>
    Std.HashSet.ofList ((menuAvailabilityFindings p c table db).toList.filterMap fun f =>
      if f.status == "EVIDENCE_GAP" then some (f.kind, f.id) else none)
  let lookup := historyLookup db
  return previous.filter fun (kind, id) =>
    isGapStillOpen p c chapters menus claims db proved lookup downstreamGaps skipCausesGaps saveBindingsGaps
      commitExclusivityGaps endingExclusionGaps eventRoleGaps guidanceGaps promptGaps menuOutcomeGaps menuLoopGaps
      menuAvailabilityGaps kind id

@[noinline] private def runFinalReportImpl (p : Program) (graph : Graph) (c : Catalog)
    (book chapters : Array Guide.Section) (table : Guide.Menus) (menus : Array GameMenu)
    (claims : Array PersistentClaim) (locale : Array LocaleOutcome) (languages : Array String)
    (baseTags : Tags) (planner : Option Planner.Export) (opts : VerifyOptions)
    (skipCauses : Option Guide.SkipCauses) (saveData : Option Guide.SaveData)
    (d : Discovery) (saveFile : Option System.FilePath) : IO (Report × Nat × Option Nat) := do
  let t0 ← IO.monoNanosNow
  let domainPh1 ← launchDomainPhase1 p graph c book chapters table menus claims locale languages d opts skipCauses saveData
  let writeTask ← match saveFile with
    | some file =>
      some <$> IO.asTask do
        let wt0 ← IO.monoNanosNow
        if let some dir := file.parent then IO.FS.createDirAll dir
        writeTapes d.db.traces file
        let wt1 ← IO.monoNanosNow
        return elapsedMs wt0 wt1
    | none => pure none
  let plannerPh1 ← match planner, opts.only, opts.targetId with
    | some _, some .deadlines, _ => pure none
    | some g, _, none => some <$> Planner.launchComparePhase1 p c g book table d.db (some baseTags)
    | _, _, _ => pure none
  let plannerTargetTask ← match planner, opts.only, opts.targetId with
    | some g, some .deadlines, _ =>
      some <$> IO.asTask (Planner.compareDeadlinesIO g book d.db)
    | some g, _, some targetId =>
      some <$> IO.asTask (Planner.compareTargetIO p c g book table d.db targetId (some baseTags))
    | _, _, _ => pure none
  let domainPh2 ← advanceDomainPhase2 domainPh1
  let plannerPh2 ← match plannerPh1 with
    | some ph1 => some <$> Planner.advanceComparePhase2 ph1
    | none => pure none
  let domainReport ← joinDomains domainPh2
  let plannerRows ← match plannerPh2, plannerTargetTask with
    | some ph2, _ => Planner.joinCompare ph2
    | none, some task => IO.wait task >>= IO.ofExcept
    | none, none => pure #[]
  let writeMs ← match writeTask with
    | some task => some <$> (IO.wait task >>= IO.ofExcept)
    | none => pure none
  let t1 ← IO.monoNanosNow
  return (Report.mk (domainReport.results ++ plannerRows), elapsedMs t0 t1, writeMs)

@[noinline] private def runEntryPasses (p : Program) (graph : Graph) (c : Catalog)
    (book chapters : Array Guide.Section) (table : Guide.Menus) (menus : Array GameMenu)
    (claims : Array PersistentClaim) (locale : Array LocaleOutcome) (languages : Array String)
    (idx : Tags) (tasks : Array Task) (opts : VerifyOptions) (exploreInputs : Bool)
    (expand : Corpus → Downstream → IO (Corpus × Downstream × Array Finding))
    (replay : Corpus → IO (Proved × Std.HashMap (String × String) SearchDiag))
    (db : Corpus) (proved : Proved) (indexed : Std.HashMap (String × String) SearchDiag)
    (cache : Downstream) (downstreamRows : Array Finding)
    (initialGaps : Array (String × String)) (skipCauses : Option Guide.SkipCauses)
    (saveData : Option Guide.SaveData) :
    IO (Corpus × Proved × Std.HashMap (String × String) SearchDiag) := do
  let mut final := db
  let mut finalProved := proved
  let mut finalCounts := indexed
  let mut cache := cache
  let mut downstreamRows := downstreamRows
  let mut gaps := initialGaps
  let cg := Thunk.mk fun _ => callGraph p graph
  let mut phaseCache : PhaseCache := {}
  let strategyMenus := strategyHiddenKeys table
  let passes := [EntryPass.title, .checkpoint, .inventory]
  -- Only a scoped report still missing evidence reaches the input fallback.
  -- Its donors come from the outstanding declarations' own checkpoints.
  let passes := if exploreInputs then passes ++ [.finish]
    else passes ++ [.transfer, .neighbors, .checkpoint, .inventory, .finish]
  for pass in passes do
    if gaps.isEmpty then break
    let missing := Std.HashSet.ofList (gaps.toList.flatMap fun (kind, id) =>
      (kind, id) :: supportingTaskKeys strategyMenus kind id)
    IO.println s!"Entry exploration ({pass.label}): {gaps.size} open rows, {final.traces.size} checked replays."
    (← IO.getStdout).flush
    let ((refined, nextPhaseCache), searchMs) ← timeIO
      (discoverEntriesCached p graph cg.get tasks idx final missing pass phaseCache (some finalProved))
    phaseCache := nextPhaseCache
    if refined.traces.size == final.traces.size then
      IO.println s!"Entry pass {pass.label}: discoverEntries {searchMs} ms (no new traces)."
      (← IO.getStdout).flush
      continue
    let ((nextFinal, nextCache, nextDownstream), passExpandMs) ← timeIO (expand refined cache)
    final := nextFinal
    cache := nextCache
    downstreamRows := nextDownstream
    let ((proofs, counts), passReplayMs) ← timeIO (replay final)
    finalProved := proofs
    finalCounts := counts
    let (nextGaps, refreshMs) ← timeIO (refreshOpenGaps p graph c book chapters table menus claims locale languages final finalProved downstreamRows opts gaps skipCauses saveData)
    gaps := nextGaps
    IO.println s!"Entry pass {pass.label}: discoverEntries {searchMs} ms, expand {passExpandMs} ms, replay {passReplayMs} ms, refreshGaps {refreshMs} ms ({gaps.size} open rows, {final.traces.size} checked replays)."
    (← IO.getStdout).flush
  return (final, finalProved, finalCounts)

private def scopeMenuTable (chapters : Array Guide.Section) (table : Guide.Menus) (sectionId : Option String) :
    Guide.Menus × Std.HashSet String :=
  let nodeIds := Std.HashSet.ofList ((chapters.flatMap (·.nodes)).toList.map (·.id))
  let refs := table.refs.fold (fun acc node ids =>
    if nodeIds.contains node then ids.foldl (·.insert ·) acc else acc) ({} : Std.HashSet String)
  let filtered := if sectionId.isNone then table else { table with
    bindings := table.bindings.filter fun m => nodeIds.contains m.parentId || refs.contains m.scriptMenuId
    hidden := table.hidden.filter fun m => m.sectionId == sectionId || m.parentId.any nodeIds.contains
    nodeAvailability := table.nodeAvailability.fold (fun acc node spec =>
      if nodeIds.contains node then acc.insert node spec else acc) {} }
  (filtered, refs)

private def verifyBookImpl (p : Program) (book : Array Guide.Section) (table : Guide.Menus) (opts : VerifyOptions)
    (preloaded : Option Corpus) (planner : Option Planner.Export)
    (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none)
    (precomputed : Option (Catalog × Tags × Tags) := none) : IO Report := do
  let chapters := book.filter fun ch => opts.sectionMatches ch.sectionId
  if chapters.isEmpty && opts.sectionId.isSome then throw (IO.userError s!"unknown section {opts.sectionId.get!}")
  let (c, preTags) ← match precomputed with
    | some (c, baseTags, idx) => pure (c, some (baseTags, idx))
    | none =>
      let c ← match catalog p book table with
        | .ok c => pure c
        | .error msg => return ⟨#[finding "menu" "source-inventory" "ERROR" msg none]⟩
      pure (c, none)
  let (table, refs) := scopeMenuTable chapters table opts.sectionId
  let menus := scopedMenus p table opts.sectionId.isSome
  let claims ← match (if opts.includes .persistent then persistentClaims p chapters c else pure #[]) with
    | .ok claims => pure (claims.filter fun claim => opts.sectionId.isNone || !claim.bindings.isEmpty)
    | .error msg => return ⟨#[finding "persistentOutcome" "guide-mappings" "ERROR" msg none]⟩
  let (baseTags, idx) := match preTags with
    | some pair => pair
    | none =>
      let baseTags := tags p book c table
      (baseTags, watchLight p baseTags)
  let tasks := workItems p book c claims menus opts skipCauses
  let graph := idx.graph p
  let localeDir := opts.dataDir / "locales"
  let (table,locale) ← loadMenuOutcomes localeDir book table
  let locale := if opts.sectionId.isNone then locale else locale.filter fun row =>
    refs.contains row.scriptMenuId || table.bindings.any (·.scriptMenuId == row.scriptMenuId)
  let languages ← loadLocaleLanguages localeDir
  let runFinalReport := runFinalReportImpl p graph c book chapters table menus claims locale languages baseTags planner opts skipCauses saveData
  let lights := opts.lights book
  let expand := fun (db : Corpus) (cache : Downstream) => do
    unless opts.includes .menus || lights do return (db, cache, #[])
    downstream p graph c book table idx db true (opts.includes .menus) lights cache
  match preloaded, opts.corpus with
  | some db, _ =>
    let (proved, indexed) ← replayProofsDetailed p tasks db
    let (report, _, _) ← runFinalReport ⟨db, proved, indexedDiags indexed, 0⟩ none
    return report
  | none, some file =>
    let db ← Corpus.read p idx file
    let (proved, indexed) ← replayProofsDetailed p tasks db
    let (report, _, _) ← runFinalReport ⟨db, proved, indexedDiags indexed, 0⟩ none
    return report
  | none, none =>
    let initial ← initialCorpus p idx
    let global := opts.only.isNone && opts.sectionId.isNone
    let exploreInputs := global || (opts.sectionId.isNone && (opts.only == some .menus || opts.only == some .badges))
    let explored ← if exploreInputs then inputCorpus p idx graph initial else pure initial
    let (db, cache, initialDownstreamRows) ← expand explored {}
    let replay ← newProofReplay p tasks
    let beforeDiscover := db.traces.size
    let (initialProofs, initialIndexed) ← replay db
    let d ← discover p graph tasks idx db (some initialProofs) (c := c) (book := book)
    let ((db, cache, downstreamRows), postExpandMs) ← timeIO do
      if d.db.traces.size == beforeDiscover then pure (d.db, cache, initialDownstreamRows)
      else expand d.db cache
    -- Reuse the pre-discover replay when the corpus did not grow. After growth,
    -- re-run the same replay pass on the final snapshot: both the report and a
    -- later `--corpus` replay then pick their Hit from the same final indexes.
    let ((proved, indexed), postReplayMs) ← timeIO do
      if db.traces.size == beforeDiscover then pure (initialProofs, initialIndexed)
      else replay db
    let (initialGaps, openGapsMs) ← timeIO (openGaps p graph c book chapters table menus claims locale languages db proved downstreamRows opts skipCauses saveData)
    IO.println s!"Post-worklist: expand {postExpandMs} ms, replay {postReplayMs} ms, openGaps {openGapsMs} ms ({initialGaps.size} open rows, {db.traces.size} checked replays)."
    (← IO.getStdout).flush
    let (final, finalProved, finalCounts) ← runEntryPasses p graph c book chapters table menus claims
      locale languages idx tasks opts exploreInputs expand replay db proved indexed cache downstreamRows initialGaps skipCauses saveData
    -- Always compute the returned Report from one full from-scratch overlapped
    -- pass on the final corpus (with an empty `{}` Downstream cache).
    let (finalReport, totalMs, writeMs) ← runFinalReport
      { d with db := final, proved := finalProved, diags := indexedDiags finalCounts d.diags }
      opts.saveCorpus
    let writePart := match writeMs with | some ms => s!", writeTapes {ms} ms" | none => ""
    let plannerPart := if planner.isSome then " (with Planner.compare)" else ""
    IO.println s!"Final report: {totalMs} ms{plannerPart}{writePart}."
    (← IO.getStdout).flush
    return finalReport

/-- Evaluate a report against a pre-indexed in-memory corpus without re-reading disk. -/
def verifyBookWithCorpus (p : Program) (book : Array Guide.Section) (table : Guide.Menus) (opts : VerifyOptions)
    (db : Corpus) (planner : Option Planner.Export := none)
    (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none)
    (precomputed : Option (Catalog × Tags × Tags) := none) : IO Report :=
  verifyBookImpl p book table opts (some db) planner skipCauses saveData precomputed

def verifyBook (p : Program) (book : Array Guide.Section) (table : Guide.Menus) (opts : VerifyOptions)
    (planner : Option Planner.Export := none)
    (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) : IO Report :=
  verifyBookImpl p book table opts none planner skipCauses saveData

def writeReport (file : System.FilePath) (r : Report) : IO Unit := do
  if let some parent := file.parent then IO.FS.createDirAll parent
  IO.FS.writeFile file ((toJson r).pretty ++ "\n")

def verifyAll (p : Program) (opts : VerifyOptions)
    (sections : Array Guide.Section) (table : Guide.Menus)
    (skipCauses : Option Guide.SkipCauses := none)
    (saveData : Option Guide.SaveData := none) : IO Unit := do
  validateOutputPaths opts
  let planner ← if (opts.includes .planner || opts.only == some .deadlines) && opts.sectionId.isNone then
    some <$> Planner.load (opts.plannerGraph.getD "planner-graph.json")
  else pure none
  let report ← verifyBook p sections table opts planner skipCauses saveData
  for f in report.results do
    if (f.kind == "planner" || f.kind == "prompt") && f.status != "PASS" then IO.println s!"{f.status} {f.id}: {f.message}"
  if let some name := opts.output then writeReport name report
  let errors := report.count "ERROR"
  let warnings := report.count "WARN"
  let gaps := report.count "EVIDENCE_GAP"
  IO.println s!"{report.count "PASS"} PASS, {errors} ERROR, {warnings} WARN, {gaps} EVIDENCE_GAP"
  if errors > 0 || (opts.strict && (warnings+gaps > 0)) then throw (IO.userError "guide verification failed")

structure BatchMutationCase where
  id : String
  dataDir : String
  output : String
  sectionId : Option String := none
  only : Option String := none
  targetId : Option String := none
  plannerGraph : Option String := none
  strict : Bool := true
  deriving FromJson, ToJson, Inhabited

structure BatchMutationManifest where
  schemaVersion : Nat := 1
  resultsOutput : Option String := none
  cases : Array BatchMutationCase := #[]
  deriving FromJson, ToJson, Inhabited

structure BatchMutationCaseStatus where
  id : String
  exitCode : Nat
  error : Option String := none
  cacheHit : Bool := false
  durationMs : Nat := 0
  deriving FromJson, ToJson, Inhabited

structure BatchMutationSummary where
  schemaVersion : Nat := 1
  corpusParseMs : Nat := 0
  cacheHits : Nat := 0
  cacheMisses : Nat := 0
  cases : Array BatchMutationCaseStatus := #[]
  deriving FromJson, ToJson, Inhabited

private def parseDomainName (value : String) : Except String Domain :=
  match value with
  | "graph" => pure Domain.graph
  | "history" => pure Domain.history
  | "persistent" => pure Domain.persistent
  | "menus" => pure Domain.menus
  | "badges" => pure Domain.badges
  | "jumps" => pure Domain.jumps
  | "planner" => pure Domain.planner
  | "deadlines" => pure Domain.deadlines
  | _ => throw s!"unknown verification domain {value}"

private structure PreparedBatchCase where
  entry : BatchMutationCase
  opts : VerifyOptions
  sections : Array Guide.Section
  table : Guide.Menus
  skipCauses : Guide.SkipCauses
  saveData : Guide.SaveData
  catalog : Catalog
  planner : Option Planner.Export
  baseTags : Tags
  idx : Tags
  key : String
  cacheHit : Bool
  prepMs : Nat

private inductive PreparedBatchItem where
  | ready (prep : PreparedBatchCase)
  | catalogError (entry : BatchMutationCase) (report : Report) (prepMs : Nat)
  | failed (status : BatchMutationCaseStatus)

/-- Run a batch of guide mutation cases in one process, parsing `corpus.json` once,
indexing distinct `Tags.cacheKey` values concurrently, and running per-case
verification concurrently while emitting `BatchMutationSummary` in manifest order. -/
def verifyBatchMutations (p : Program) (manifestPath corpusPath : System.FilePath)
    (load : System.FilePath → IO (Array Guide.Section × Guide.Menus × Guide.SkipCauses × Guide.SaveData)) :
    IO Unit := do
  let manifestJson ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestPath))
  let manifest ← IO.ofExcept (fromJson? (α := BatchMutationManifest) manifestJson)
  unless manifest.schemaVersion == 1 do
    throw (IO.userError s!"unsupported batch mutation manifest schemaVersion {manifest.schemaVersion}")
  let (tapes, corpusParseMs) ← timeIO (Corpus.parseTapes corpusPath)
  -- Phase 1: Prepare each case in manifest order to determine distinct cache keys
  -- and deterministic cacheHit / cacheHits / cacheMisses accounting.
  let mut seenKeys : Std.HashSet String := {}
  let mut distinctIdx : Array (String × Tags) := #[]
  let mut cacheHits := 0
  let mut cacheMisses := 0
  let mut prepared : Array PreparedBatchItem := Array.mkEmpty manifest.cases.size
  for entry in manifest.cases do
    let startNs ← IO.monoNanosNow
    let item ← try
      let onlyDomain ← match entry.only with
        | some v => some <$> IO.ofExcept (parseDomainName v)
        | none => pure none
      let opts : VerifyOptions := {
        corpus := some corpusPath
        dataDir := entry.dataDir
        plannerGraph := entry.plannerGraph.map System.FilePath.mk
        sectionId := entry.sectionId
        only := onlyDomain
        targetId := entry.targetId
        strict := entry.strict
        output := some entry.output
      }
      IO.ofExcept opts.checkCorpusModes
      let (sections, table, skipCauses, saveData) ← load opts.dataDir
      let chapters := sections.filter fun ch => opts.sectionMatches ch.sectionId
      if chapters.isEmpty && opts.sectionId.isSome then
        throw (IO.userError s!"unknown section {opts.sectionId.get!}")
      match catalog p sections table with
      | .error msg =>
        let prepMs := elapsedMs startNs (← IO.monoNanosNow)
        pure (.catalogError entry ⟨#[finding "menu" "source-inventory" "ERROR" msg none]⟩ prepMs)
      | .ok c =>
        let planner ← if (opts.includes .planner || opts.only == some .deadlines) && opts.sectionId.isNone then
          some <$> Planner.load (opts.plannerGraph.getD "planner-graph.json")
        else pure none
        let baseTags := tags p sections c table
        let idx := watchLight p baseTags
        let key := idx.cacheKey
        let hit := seenKeys.contains key
        if hit then
          cacheHits := cacheHits + 1
        else
          seenKeys := seenKeys.insert key
          cacheMisses := cacheMisses + 1
          distinctIdx := distinctIdx.push (key, idx)
        let prepMs := elapsedMs startNs (← IO.monoNanosNow)
        pure (.ready {
          entry, opts, sections, table, skipCauses, saveData,
          catalog := c, planner, baseTags, idx, key, cacheHit := hit, prepMs
        })
    catch e =>
      let prepMs := elapsedMs startNs (← IO.monoNanosNow)
      pure (.failed {
        id := entry.id
        exitCode := 1
        error := some (toString e)
        cacheHit := false
        durationMs := prepMs
      })
    prepared := prepared.push item
  -- Phase 2: Index each distinct Tags.cacheKey concurrently on dedicated coordinator
  -- tasks (Corpus.indexTapes dispatches leaf tasks onto the shared worker pool).
  let indexTasks ← distinctIdx.mapM fun (key, idx) => do
    let task ← IO.asTask (prio := .dedicated) (Corpus.indexTapes p idx tapes)
    return (key, task)
  let mut cache : Std.HashMap String (Except IO.Error Corpus) := {}
  for (key, task) in indexTasks do
    cache := cache.insert key (← IO.wait task)
  -- Phase 3: Run per-case verification and report writing concurrently on dedicated
  -- coordinator tasks, then await in manifest order for deterministic output.
  let caseTasks ← prepared.mapM fun item => do
    match item with
    | .failed status =>
      return (status.id, status.cacheHit, status.durationMs, Sum.inl status)
    | .catalogError entry report prepMs =>
      let task ← IO.asTask (prio := .dedicated) do
        let t0 ← IO.monoNanosNow
        try
          writeReport entry.output report
          let elapsed := prepMs + elapsedMs t0 (← IO.monoNanosNow)
          return {
            id := entry.id
            exitCode := 1
            error := some "guide verification failed"
            cacheHit := false
            durationMs := elapsed
          }
        catch e =>
          let elapsed := prepMs + elapsedMs t0 (← IO.monoNanosNow)
          return {
            id := entry.id
            exitCode := 1
            error := some (toString e)
            cacheHit := false
            durationMs := elapsed
          }
      return (entry.id, false, prepMs, Sum.inr task)
    | .ready prep =>
      match cache[prep.key]? with
      | some (.ok db) =>
        let task ← IO.asTask (prio := .dedicated) do
          let t0 ← IO.monoNanosNow
          try
            let report ← verifyBookWithCorpus p prep.sections prep.table prep.opts db prep.planner
              (some prep.skipCauses) (some prep.saveData) (some (prep.catalog, prep.baseTags, prep.idx))
            writeReport prep.entry.output report
            let errors := report.count "ERROR"
            let warnings := report.count "WARN"
            let gaps := report.count "EVIDENCE_GAP"
            let failed := errors > 0 || (prep.opts.strict && (warnings + gaps > 0))
            let elapsed := prep.prepMs + elapsedMs t0 (← IO.monoNanosNow)
            return {
              id := prep.entry.id
              exitCode := if failed then 1 else 0
              error := if failed then some "guide verification failed" else none
              cacheHit := prep.cacheHit
              durationMs := elapsed
            }
          catch e =>
            let elapsed := prep.prepMs + elapsedMs t0 (← IO.monoNanosNow)
            return {
              id := prep.entry.id
              exitCode := 1
              error := some (toString e)
              cacheHit := prep.cacheHit
              durationMs := elapsed
            }
        return (prep.entry.id, prep.cacheHit, prep.prepMs, Sum.inr task)
      | some (.error e) =>
        return (prep.entry.id, prep.cacheHit, prep.prepMs, Sum.inl {
          id := prep.entry.id
          exitCode := 1
          error := some (toString e)
          cacheHit := prep.cacheHit
          durationMs := prep.prepMs
        })
      | none =>
        return (prep.entry.id, prep.cacheHit, prep.prepMs, Sum.inl {
          id := prep.entry.id
          exitCode := 1
          error := some s!"missing indexed corpus for cache key {prep.key}"
          cacheHit := prep.cacheHit
          durationMs := prep.prepMs
        })
  let mut statuses : Array BatchMutationCaseStatus := Array.mkEmpty manifest.cases.size
  for (id, hit, prepMs, result) in caseTasks do
    let status ← match result with
      | .inl s => pure s
      | .inr task =>
        match ← IO.wait task with
        | .ok s => pure s
        | .error e =>
          pure {
            id
            exitCode := 1
            error := some (toString e)
            cacheHit := hit
            durationMs := prepMs
          }
    statuses := statuses.push status
  let summary : BatchMutationSummary := {
    schemaVersion := 1
    corpusParseMs
    cacheHits
    cacheMisses
    cases := statuses
  }
  if let some resultsPath := manifest.resultsOutput then
    let file : System.FilePath := resultsPath
    if let some parent := file.parent then IO.FS.createDirAll parent
    IO.FS.writeFile file ((toJson summary).pretty ++ "\n")
  IO.println s!"Batch mutations: {statuses.size} cases, {cacheHits} cache hits, {cacheMisses} cache misses, corpus parse {corpusParseMs} ms"

def diffReports (left right : String) : IO Unit := do
  let read := fun (path : String) => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    IO.ofExcept (fromJson? (α := Report) json)
  let before ← read left
  let after ← read right
  let key := fun f : Finding => (f.kind,f.id)
  let old := Std.HashMap.ofList (before.results.toList.map fun f => (key f,f.status))
  let new := Std.HashMap.ofList (after.results.toList.map fun f => (key f,f.status))
  for k in ((old.toList ++ new.toList).map Prod.fst).eraseDups do
    if old[k]? != new[k]? then IO.println s!"{k.1} {k.2}: {old[k]?.getD "absent"} → {new[k]?.getD "absent"}"

end Clannad.Verify
