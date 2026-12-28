import Clannad.SkillPanels
import Clannad.MenuPath
import Clannad.Verify.Corpus

namespace Clannad.Verify.MenuContinuations

private inductive Failure where
  | gap (detail : String)
  | error (detail : String)

private abbrev Check := Except Failure

private def row (id : String) (check : Check String) : Finding :=
  match check with
  | .ok msg => finding "menuLoop" id "PASS" msg none
  | .error (.gap msg) => finding "menuLoop" id "EVIDENCE_GAP" msg none
  | .error (.error msg) => finding "menuLoop" id "ERROR" msg none

private def site (p : Program) (scene : String) (line : Nat) : Check Cursor :=
  ((sceneId scene).bind fun id => atLine p id line).mapError Failure.error

private def choose (p : Program) (s : State) (i : Nat) : Check State := do
  let some next := transition p s (.choose i) | throw (.error s!"option {i} is not executable")
  return next

/-- Follow only automatic instructions. A different input boundary cannot be
skipped to manufacture a return or a continuation. -/
private def advance (p : Program) (start : State) (stops : Array Cursor)
    (backgrounds : Array Nat := #[]) : Check State := do
  let mut s := start
  let mut shown := backgrounds.isEmpty
  let mut progress := RunProgress.start s.cursor s.stack
  repeat
    let some pos := s.cursor | throw (.error "returned to title before the expected continuation")
    if stops.contains pos || (menuShape p pos).isSome then
      unless shown do throw (.error s!"expected background from {backgrounds} before {repr pos}")
      return s
    if !shown then
      if let some (.event (.background asset)) := (p.fetch pos).map Instr.op then
        shown := backgrounds.contains asset
    let some next := transition p s .advance |
      throw (.gap s!"automatic continuation interrupted at {repr pos}")
    let some more := progress.step pos s.stack .advance next.cursor false | break
    progress := more
    s := next
  throw (.gap "cyclic automatic continuation")

private def points (db : Corpus) (pos : Cursor) : Check (Array Checkpoint) := do
  let some ps := db.pool[pos]? | throw (.gap s!"missing reachable checkpoint at {repr pos}")
  if ps.isEmpty then throw (.gap s!"no replay at {repr pos}")
  return ps

private def optionIds (menu : Guide.Menu) : Array String :=
  menu.choices.filterMap (·.nodeId)

private def reduced (p : Program) (db : Corpus) (table : Guide.Menus)
    (nodes : Std.HashMap String Guide.Node) (menu : Guide.Menu) (pos : Cursor) : Check String := do
  let ids := optionIds menu
  let exits := ids.filter fun id => (nodes[id]?.bind (·.returnsToReducedMenu)).isNone
  unless exits.size == 1 && ids.size == menu.choices.size && ids.size == 3 do
    throw (.error "expected a single direct exit and two distinct detours")
  let some stop := menuDispatchEnd? p pos | throw (.error "missing common option continuation")
  let join : Cursor := ⟨pos.scene,stop⟩
  if (p.fetch join).isNone then throw (.error "missing rejoin instruction")
  let some (_,opts) := menuShape p pos | throw (.error "missing original menu")
  unless opts.size == 3 && (Array.range 3).all (fun i => menu.choices.any (·.index == i)) do
    throw (.error "incomplete original answers")
  let mut arms := #[]
  let mut seen := #[]
  for opt in menu.choices do
    let some id := opt.nodeId | throw (.error "missing option binding")
    let destination := nodes[id]?.bind (·.returnsToReducedMenu)
    let target ← match destination with
      | none => pure join
      | some key => do
        let some sub := table.hidden.find? (·.scriptMenuId == key) |
          throw (.error s!"{id}: unknown reduced menu {key}")
        let loc ← site p sub.scene sub.menuLine
        let some (_, choices) := menuShape p loc | throw (.error s!"{key} is not a physical menu")
        unless choices.size + 1 == ids.size && !seen.contains loc &&
            sub.scene == menu.scene && sub.choices.size == choices.size &&
            sub.choices.all (fun c => (choices[c.index]?.bind (·.serial)) == c.serial.bind String.toNat?) do
          throw (.error s!"{id}: expected a distinct menu with one option removed")
        pure loc
    if destination.isSome then seen := seen.push target
    -- At the original question the previous-detour marker is clear.
    -- With the marker set the script must bypass the submenu and rejoin.
    let valid := MenuPath.reduced p pos opt.index target join [] ||
      (destination.isSome && target != join && Id.run do
        let some marker := (match pos with
          | ⟨4418,226⟩ => some 406
          | ⟨425,561⟩ => some 843
          | _ => none) | return false
        return MenuPath.marked p pos opt.index target join ⟨.f,marker⟩)
    unless valid && (destination.isNone || target != join) do
      throw (.error s!"{id}: invalid automatic detour or rejoin")
    arms := arms.push (opt,id,destination,target)
  let roots ← points db pos
  for (opt,id,destination,target) in arms do
    for root in roots do
      let boundary ← advance p (← choose p root.path.state opt.index) #[join]
      unless boundary.cursor == some target do
        throw (.error s!"{id}: first VM boundary disagrees with reduced menu binding {destination}")
      if destination.isSome then
        -- Both remaining answers (including the second detour) must rejoin
        -- automatically. No third player input may be required.
        for i in [:ids.size - 1] do
          let final ← advance p (← choose p boundary i) #[join]
          unless final.cursor == some join do
            throw (.error s!"{id}: reduced option {i} did not rejoin automatically")
  return s!"checked direct exit {exits[0]!} and both reduced menus at {roots.size} reachable entries"

private def flagTests (p : Program) (pos : Cursor) : Check (List Slot × Cursor) := do
  let some (.test expr onFalse) := (p.fetch pos).map Instr.op |
    throw (.error s!"expected a room test at {repr pos}")
  let flags ← (conjuncts expr).mapM fun e => do
    let .bin .eq (.read slot) (.lit 1) := e |
      throw (.error s!"unexpected search predicate at {repr pos}")
    pure slot
  return (flags, ⟨pos.scene,onFalse⟩)

/-- Each first visit is the false arm of a script test which sets exactly
that room's flag. Compare the full conjunction before sampling either arm. -/
private def roomFlags (p : Program) (nodes : Std.HashMap String Guide.Node)
    (rooms : Array String) : Check (List Slot) := do
  let mut flags := []
  for id in rooms do
    let some #[point] := nodes[id]?.bind (·.scriptPoints) |
      throw (.error s!"{id}: expected one first-visit observation")
    let loc ← site p point.scene point.line
    let ([flag], onFalse) ← flagTests p loc | throw (.error s!"{id}: expected one room flag")
    unless point.branch == some false &&
        (p.fetch onFalse).any (·.op == .set flag (.lit 1)) && !flags.contains flag do
      throw (.error s!"{id}: not a distinct first visit setting its own room flag")
    flags := flag :: flags
  return flags

private def checkRooms (p : Program) (guardSite : Cursor) (flags : List Slot) : Check Cursor := do
  let (tests, no) ← flagTests p guardSite
  unless tests.length == flags.length && flags.all tests.contains do
    throw (.error s!"declared rooms disagree with the VM guard at {repr guardSite}")
  return no

private def search (p : Program) (db : Corpus) (nodes : Std.HashMap String Guide.Node)
    (menus : Std.HashMap String Cursor) (ch : Guide.Section) (menu : Guide.Menu)
    (pos : Cursor) (returns : Array Guide.Node) (loops : Std.HashSet (Cursor × Nat)) : Check String := do
  let some rooms := nodes[menu.parentId]?.bind (·.searchRooms) |
    throw (.error "search returns have no room inventory")
  unless MenuPath.isMenu p pos do throw (.error "invalid search menu")
  let flags ← roomFlags p nodes rooms
  unless returns.size == rooms.size && !returns.isEmpty do
    throw (.error "the search needs one return per room")
  let mut common : Option (Cursor × String) := none
  let mut stops := #[]
  let mut exhausted := false
  let mut repeated := false
  for n in returns do
    let #[edge] := ch.edges.filter (·.fromId == n.id) |
      throw (.error s!"{n.id}: expected one exit after exhaustion")
    let exits ← ((nodes[edge.to]?.bind (·.scriptPoints)).getD #[]).mapM fun pt => site p pt.scene pt.line
    let sources := n.scriptPoints.getD #[]
    if exits.isEmpty || sources.isEmpty || exits.any (fun dst => (p.fetch dst).isNone) then throw (.error s!"{n.id}: missing search return or exit")
    for pt in sources do
      let src ← site p pt.scene pt.line
      let some (.go pc) := (p.fetch src).map Instr.op | throw (.error s!"{n.id}: expected a loop jump")
      let gate : Cursor := ⟨src.scene,pc⟩
      if common.any (· != (gate,edge.to)) || (← checkRooms p gate flags) != pos then
        throw (.error s!"{n.id}: search returns disagree on the exhaustion guard, menu or exit")
      unless MenuPath.search p src pos flags exits.toList none do
        throw (.error s!"{n.id}: invalid exhaustion continuation")
      stops := exits
      common := some (gate,edge.to)
      for cp in db.pool[src]?.getD #[] do
        let done := MenuPath.visited cp.path.state.regs flags
        let next ← advance p cp.path.state exits
        unless (if done then next.cursor.any exits.contains else next.cursor == some pos) do
          throw (.error s!"{n.id}: VM search continuation disagrees with visited rooms")
        exhausted := exhausted || done
        repeated := repeated || !done
  let mut missing := none
  for opt in menu.choices do
    let some id := opt.nodeId | throw (.error "missing search choice")
    let some n := nodes[id]? | throw (.error s!"unknown search choice {id}")
    let retry := n.jumps.filter (·.kind == .retry)
    if retry.isEmpty && n.retryAfter.isNone && !loops.contains (pos,opt.index) then continue
    let some subset := n.retryAfter | throw (.error s!"{id}: missing retry predicate")
    unless subset.all rooms.contains && retry.size == 1 && retry[0]!.target.nodeId == menu.parentId do
      throw (.error s!"{id}: incorrect retry menu or rooms")
    let subFlags ← roomFlags p nodes subset
    let some entry := menuOptionEntry? p pos opt.index | throw (.error s!"{id}: missing option entry")
    let forward ← checkRooms p ⟨pos.scene,entry⟩ subFlags
    let #[edge] := ch.edges.filter (fun e => e.fromId == id && e.to != menu.parentId) |
      throw (.error s!"{id}: missing submenu")
    unless menus[edge.to]? == some forward do throw (.error s!"{id}: wrong search submenu")
    unless !stops.contains forward && MenuPath.isMenu p forward &&
        MenuPath.search p pos pos flags stops.toList (some (opt.index,subFlags,forward)) do
      throw (.error s!"{id}: invalid retry continuation")
    let mut retried := false
    let mut continued := false
    for cp in db.pool[pos]?.getD #[] do
      let done := MenuPath.visited cp.path.state.regs subFlags
      let next ← advance p (← choose p cp.path.state opt.index) #[]
      unless next.cursor == some (if done then pos else forward) do
        throw (.error s!"{id}: retry disagrees with VM at trace {cp.hit.trace}")
      retried := retried || done
      continued := continued || !done
    unless retried && continued do missing := some id
  unless exhausted && repeated do throw (.gap "need both exhausted and continuing search replays")
  if let some id := missing then throw (.gap s!"{id}: missing one side of the retry")
  return s!"checked {flags.length} distinct room flags, search exhaustion, returns and submenu retries"

/-- Read the tested skill register from this option's own dispatch arm.
Replay that option at the reachable menu states, including visits that took
a sibling in the original trace. The panel must retry exactly at Master. -/
private def master (p : Program) (db : Corpus) (pos : Cursor) (opt : Guide.Choice) : Check String := do
  let some pc := menuOptionEntry? p pos opt.index | throw (.error "missing skill option entry")
  let some (.test expr _) := (p.fetch ⟨pos.scene,pc⟩).map Instr.op |
    throw (.error "missing skill-level test")
  let .bin .eq (.read level) (.lit _) :: _ := conjuncts expr |
    throw (.error "expected a skill-level register")
  unless MenuPath.master p pos opt.index level do
    throw (.error "invalid skill retry or level change")
  let mut retried := false
  let mut continued := false
  for cp in ← points db pos do
    let s := cp.path.state
    let some caller := s.stack.head? | throw (.gap "skill panel lacks its caller")
    let maxed := s.regs.read level == 2
    -- Some successful arms bypass the fallthrough of the last option.
    -- Check the real return address and the level change on every arm.
    let next ← advance p (← choose p s opt.index) #[caller]
    let ok := if maxed then next.cursor == some pos && next.stack == s.stack &&
        next.regs.read level == 2
      else next.cursor == some caller && next.stack == s.stack.tail &&
        next.regs.read level == s.regs.read level + 1
    unless ok do
      throw (.error s!"skill retry disagrees with VM level {s.regs.read level} at trace {cp.hit.trace}")
    retried := retried || maxed
    continued := continued || !maxed
  unless retried && continued do throw (.gap "need both Master and advancing replays")
  return "Master returns to this panel and lower levels advance"

private def directReturn (p : Program) (db : Corpus) (n : Guide.Node) (dst : Cursor)
    (table : Guide.Menus) : Check String := do
  let mut sources := #[]
  for m in table.bindings do
    unless m.role == "live-choice" do continue
    for opt in m.choices do
      if opt.nodeId == some n.id then
        sources := sources.push (← site p m.scene m.menuLine,some opt.index)
  for pt in n.scriptPoints.getD #[] do
    sources := sources.push (← site p pt.scene pt.line,none)
  unless !sources.isEmpty && sources.all (fun (src,i) => MenuPath.direct p src i dst) do
    throw (.error "unbound or invalid automatic menu return")
  let mut count := 0
  for (src,i) in sources do
    for cp in ← points db src do
      let s := cp.path.state
      let start ← match i with
        | some k => choose p s k
        | none => pure s
      let next ← advance p start #[]
      unless next.cursor == some dst do throw (.error "first decision is not the declared return menu")
      count := count + 1
  return s!"next input is the return menu at {count} reachable entries"

/-- A removed declaration must not hide its own obligation. Look for a
smaller hidden menu before the shared join, even on unmarked options. -/
private def reachesReduced (p : Program) (db : Corpus) (table : Guide.Menus)
    (pos : Cursor) (menu : Guide.Menu) : Bool := Id.run do
  let smaller := table.hidden.filter fun h =>
    h.scene == menu.scene && h.choices.size + 1 == menu.choices.size && h.sectionId.isSome
  -- A shared follow-up question can also have one fewer answer. Removing
  -- different detours must lead to distinct physical menus.
  if smaller.size < 2 then return false
  let some pc := menuDispatchEnd? p pos | return false
  let root := ((db.pool[pos]?.bind (·[0]?)).map (·.path.state)).getD {cursor := some pos}
  let mut targets := #[]
  for opt in menu.choices do
    let .ok s := choose p root opt.index | continue
    let .ok next := advance p s #[⟨pos.scene,pc⟩] | continue
    if smaller.any (fun h => (atLine p pos.scene h.menuLine).toOption == next.cursor) &&
        !targets.contains next.cursor then
      targets := targets.push next.cursor
      if targets.size == 2 then return true
  return false

/-- A physical pick is independent of the chapter in which its alias is displayed. -/
private def pickSite (c : Catalog) (r : Guide.Ref) : Check (Cursor × Nat) := do
  let sites := c.goals[r.nodeId]?.getD #[]
  let some first := sites[0]? | throw (.error s!"unknown choice: {r.nodeId}")
  let some (.choose i) := first.action | throw (.error s!"not a choice: {r.nodeId}")
  unless sites.all (fun o => o.cursor == first.cursor && o.action == first.action) do
    throw (.error s!"expected one physical choice at {r.nodeId}")
  unless c.sectionsByNode[r.nodeId]? == some r.sectionId do throw (.error s!"wrong section at {r.nodeId}")
  return (first.cursor,i)

private def picked (cp : Checkpoint) (choice : Cursor × Nat) : Bool :=
  cp.memory.current.any fun (s,i) => s.cursor == some choice.1 && i == choice.2

private structure PanelGate where
  parent : String
  guardPos : Cursor
  choice : Cursor × Nat

private def panelGate (p : Program) (c : Catalog) (ch : Guide.Section)
    (m : Guide.Menu) (q : SkillPanels.Panel) : Check PanelGate := do
  let #[edge] := ch.edges.filter fun e => e.to == m.parentId &&
    (c.nodes[e.fromId]?.bind (·.choiceRef)).isSome | throw (.error "missing historical panel entry")
  let some arm := c.nodes[edge.fromId]? | throw (.error "unknown entry")
  let some question := arm.choiceRef | throw (.error "missing earlier prank")
  let choice ← pickSite c question
  let some #[pt] := arm.scriptPoints | throw (.error "missing guard point")
  let guardPos ← site p pt.scene pt.line
  let prior : Cursor := if q.last then ⟨1428,1092⟩ else ⟨1004,107⟩
  let src : Cursor := if q.last then ⟨1009,2⟩ else ⟨1006,0⟩
  unless choice == (prior,0) && pt.branch == some false && guardPos == src &&
      SkillPanels.gate p guardPos q.pos q.last do
    throw (.error s!"{m.parentId}: invalid historical panel dispatch")
  return ⟨m.parentId,guardPos,choice⟩

/-- Compare the earlier answer with the actual next input, including skips. -/
private def replayGate (p : Program) (db : Corpus) (q : SkillPanels.Panel) (g : PanelGate) : Check Unit := do
  let ⟨parent,guardPos,choice⟩ := g
  let mut visible := false
  let mut hidden := false
  for cp in ← points db guardPos do
    let s := cp.path.state
    let some caller := s.stack.head? | throw (.gap "missing panel caller")
    let showMenu := picked cp choice
    let automaticBread := !showMenu && q.last
    let next ← advance p s #[caller] (if automaticBread then #[4040166275] else #[])
    unless next.cursor == some (if showMenu then q.pos else caller) do
      throw (.error s!"{parent}: menu disagrees with earlier prank on trace {cp.hit.trace}")
    visible := visible || showMenu
    hidden := hidden || !showMenu
  unless visible && hidden do throw (.gap s!"{parent}: need shown and skipped panels")

/-- F100, F101, F103 and F104 are the four script skills, in menu order.
F124 counts newly mastered skills. F125 records the class change at the
end of the last panel. A failed attempt may still change a scene flag. -/
private def skillSlots := SkillPanels.skills.toArray

private def skillPanel (p : Program) (db : Corpus) (q : SkillPanels.Panel)
    (rs : List Store) (gate : Option PanelGate) (nap : Cursor × Nat) : Check Nat := do
  let pos := q.pos
  let states ← points db pos
  if let some g := gate then replayGate p db q g
  for cp in states do
    let regs := cp.path.state.regs
    unless rs.any (fun r => SkillPanels.agrees (SkillPanels.frame r false) regs) &&
        regs.read MenuPath.night == truth (picked cp nap) do
      throw (.error s!"{pos.scene}: invalid panel input at trace {cp.hit.trace}")
  let mut checked := 0
  let last := q.last
  let mut classChanged := false
  for i in [:q.size] do
    let regular := q.regular.contains i
    let advanceAtMax := last && i == 1
    let failure := q.size == 5 && !regular && i < skillSlots.size
    let mut seen := #[]
    let mut locations := #[]
    for cp in states do
      let s := cp.path.state
      let some caller := s.stack.head? | throw (.gap "missing skill caller")
      let level := if regular then s.regs.read skillSlots[i]! else 0
      if pos.scene == 1001 && level != 0 then
        throw (.error "the opening prank can exceed level one")
      let retry := failure || (regular && level == 2 && !advanceAtMax)
      let mut rooms := #[]
      if advanceAtMax then rooms := #[883682272] -- Akio's room
      else if last && i == 4 then rooms := #[4040166275] -- bread scene
      else if regular && i == 1 && level == 1 then
        -- The reference room and principal's office have distinct daytime
        -- and evening backgrounds. Match the asset actually shown.
        let slept := picked cp nap
        rooms := if slept then #[4103820149,2143226881] else #[356298766,4033840047]
        if !locations.contains slept then locations := locations.push slept
      let next ← advance p (← choose p s i) #[caller] rooms
      unless (if retry then next.cursor == some pos && next.stack == s.stack
          else next.cursor == some caller && next.stack == s.stack.tail) do
        throw (.error s!"{pos.scene}/{i}: wrong continuation at level {level} on trace {cp.hit.trace}")
      for j in [:skillSlots.size] do
        let slot : Slot := skillSlots[j]!
        let delta := if regular && j == i && level < 2 then 1 else 0
        unless next.regs.read slot == s.regs.read slot + delta do
          throw (.error s!"{pos.scene}/{i}: wrong skill change at F[{slot.index}] on trace {cp.hit.trace}")
      let count := SkillPanels.mastered next.regs
      if last && count == skillSlots.size then classChanged := true
      unless s.regs.read ⟨.f,124⟩ == SkillPanels.mastered s.regs && next.regs.read ⟨.f,124⟩ == count &&
          next.regs.read ⟨.f,125⟩ == (if last && count == skillSlots.size then 1 else 0) do
        throw (.error s!"{pos.scene}/{i}: inconsistent Master count or class change on trace {cp.hit.trace}")
      if !seen.contains level then seen := seen.push level
      checked := checked + 1
    if regular && q.size == 5 && ![0,1,2].all seen.contains then
      throw (.gap s!"{pos.scene}/{i}: missing skill level")
    if regular && i == 1 && !last && q.size > 2 && locations.size != 2 then
      throw (.gap s!"{pos.scene}/{i}: missing a level 2 location")
  if last && !classChanged then throw (.gap "no final prank completing the fourth skill")
  return checked

private def skillPanels (p : Program) (c : Catalog) (db : Corpus) (ch : Guide.Section)
    (table : Guide.Menus) (condition : String) (room : Guide.Ref) (certify : Bool) : Check String := do
  let some (.all clauses) := c.nodes[condition]?.bind (·.conditionFormula)
    | throw (.error "missing Master condition")
  let nap ← pickSite c room
  let mut skills : Std.HashSet (Cursor × Nat) := {}
  let mut columns := #[]
  for clause in clauses do
    let .atLeast minimum items := clause | continue
    unless minimum == 2 && !items.isEmpty do throw (.error "Master requires two successes per skill")
    let mut column := none
    for item in items do
      let .picked r := item | throw (.error "skill must reference a choice")
      let key ← pickSite c r
      unless key.2 < skillSlots.size && column.all (· == key.2) && !skills.contains key do
        throw (.error s!"duplicate or mixed skill at {r.nodeId}")
      column := some key.2
      skills := skills.insert key
    if columns.contains column then throw (.error "repeated skill column")
    columns := columns.push column
  unless columns.size == skillSlots.size do throw (.error "incomplete Master skill set")
  -- The introductory offer uses its own serial. Later menus share the
  -- first option, including those with failures, exits and the special prank.
  let panels := (gameMenus p).filter fun m =>
    (m.choices[0]?.bind (·.serial)).any fun n => n == 4000020 || n == 17001020
  unless skills.toList.all (fun (pos,_) => panels.any (·.cursor == pos)) do
    throw (.error "non-panel choice included as a skill")
  unless panels.size == SkillPanels.panels.length && nap == (⟨5418,218⟩,0) &&
      (!certify || (FlagBits.audit SkillPanels.watched p && SkillPanels.sources p)) do
    throw (.error "invalid panel inventory or historical flag producers")
  -- Finish every static obligation before a missing checkpoint can yield a gap.
  let mut rs := [SkillPanels.initial]
  let mut jobs := #[]
  for q in SkillPanels.panels do
    let some menu := panels.find? (·.cursor == q.pos) | throw (.error "missing physical skill panel")
    let binding := table.bindings.find? fun m =>
      m.role == "live-choice" && m.scriptMenuId == scriptKey menu.cursor.scene menu.line &&
      c.sectionsByNode[m.parentId]? == some ch.sectionId
    unless menu.choices.size == q.size && binding.isSome == (q.size == 5) &&
        (menu.choices.any (·.serial == some 4016300)) == q.last &&
        (menu.choices.any (·.serial == some 4013310)) == (q.pos.scene == 1006) do
      throw (.error "incorrect skill panel binding")
    let mut gate := none
    for i in [:q.size] do
      let regular := q.regular.contains i
      unless regular == skills.contains (q.pos,i) do throw (.error s!"{q.pos.scene}/{i}: wrong skill")
      if let some m := binding then
        let some id := m.choices[i]?.bind (·.nodeId) |
          if i == 4 && q.pos.scene == 1006 then continue
          throw (.error "missing skill option")
        let some n := c.nodes[id]? | throw (.error "unbound skill option")
        let back := n.jumps.filter (·.kind == .retry)
        let retry := i < skillSlots.size && !(q.last && i == 1)
        unless (if retry then back.size == 1 && back[0]!.target.nodeId == m.parentId &&
            back[0]!.target.sectionId == ch.sectionId && ch.edges.any (fun e => e.fromId == id && e.to == m.parentId)
          else back.isEmpty) do throw (.error s!"{m.parentId}/{i}: wrong retry binding")
    if let some m := binding then
      if q.last || q.pos.scene == 1006 then gate := some (← panelGate p c ch m q)
    if certify && !q.checkAll p rs then throw (.error s!"{q.pos.scene}: invalid automatic skill continuation")
    jobs := jobs.push (q,rs,gate)
    rs := SkillPanels.extend q rs
  if certify && !SkillPanels.Itinerary.check p (Solver.buildGraph p #[]) then
    throw (.error "skill panel order, caller or entry levels disagree with VM prefixes")
  let mut total := 0
  for (q,inputs,gate) in jobs do
    total := total + (← skillPanel p db q inputs gate nap)
  return s!"checked {panels.size} panels and {total} sibling replays against the four skills, locations and class change"

def findings (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (menus : Std.HashMap String Cursor) (loops : Std.HashSet (Cursor × Nat)) (certify : Bool := true) : Array Finding := Id.run do
  let mut out := #[]
  for ch in book do
    let nodes := Std.HashMap.ofList (ch.nodes.toList.map fun n => (n.id,n))
    let mut returns : Std.HashMap String (Array Guide.Node) := {}
    let mut hasSkills := false
    for n in ch.nodes do
      if let some (.skills condition room _) := n.targetRule then
        hasSkills := true
        out := out.push (row ("skills/" ++ n.id) (skillPanels p c db ch table condition room certify))
      for jump in n.jumps do
        if jump.kind != .menuReturn then continue
        let dst := jump.target.nodeId
        let hasExit := ch.edges.any fun e =>
          e.fromId == n.id && (nodes[e.to]?.bind (·.dateRole)) != some "exit"
        if hasExit || (nodes[dst]?.bind (·.searchRooms)).isSome then
          returns := returns.alter dst (fun ns => some ((ns.getD #[]).push n))
        else if !ch.edges.any (·.fromId == n.id) then
          let some pos := menus[dst]? |
            out := out.push (row ("return/" ++ n.id) (.error (.error "unbound menu return")))
            continue
          out := out.push (row ("return/" ++ n.id) (directReturn p db n pos table))
    for m in table.bindings do
      unless m.role == "live-choice" && nodes.contains m.parentId do continue
      let opts := (optionIds m).filterMap (fun id => nodes[id]?)
      let searchMenu := returns.contains m.parentId || (nodes[m.parentId]?.bind (·.searchRooms)).isSome ||
        opts.any (·.retryAfter.isSome)
      let some pos := menus[m.parentId]? |
        let missing := fun id => row id (.error (.error "unbound continuation menu"))
        if opts.any (·.returnsToReducedMenu.isSome) then
          out := out.push (missing ("reduced/" ++ m.parentId))
        if searchMenu then out := out.push (missing ("search/" ++ m.parentId))
        else if !m.choices.any (·.outcome.isSome) then
          for n in opts do
            if n.jumps.any (·.kind == .retry) then out := out.push (missing ("master/" ++ n.id))
        continue
      if opts.any (·.returnsToReducedMenu.isSome) || reachesReduced p db table pos m then
        out := out.push (row ("reduced/" ++ m.parentId) (reduced p db table nodes m pos))
      if searchMenu then
        out := out.push (row ("search/" ++ m.parentId)
          (search p db nodes menus ch m pos (returns[m.parentId]?.getD #[]) loops))
        continue
      -- Every binding of a shared skill panel needs its own retry links.
      -- A sibling chapter's links cannot cover a missing declaration here.
      let panel := m.choices.any fun opt => Id.run do
        unless loops.contains (pos,opt.index) do return false
        let some pc := menuOptionEntry? p pos opt.index | return false
        return match (p.fetch ⟨pos.scene,pc⟩).map Instr.op with
          | some (.test (.bin .eq (.read _) (.lit 2)) _) => true
          | _ => false
      unless panel || opts.any (fun n => n.jumps.any (·.kind == .retry)) do continue
      if m.choices.any (·.outcome.isSome) then
        unless hasSkills do
          out := out.push (row ("skills/" ++ m.parentId) (.error (.error "missing skill rule")))
        continue
      for opt in m.choices do
        let some id := opt.nodeId | continue
        let jumps := ((nodes[id]?.map (·.jumps)).getD #[]).filter (·.kind == .retry)
        if jumps.isEmpty && !loops.contains (pos,opt.index) then continue
        let check := if jumps.size == 1 && jumps[0]!.target.nodeId == m.parentId &&
            ch.edges.any (fun e => e.fromId == id && e.to == m.parentId) then
            master p db pos opt
          else .error (.error "missing or misdirected skill retry")
        out := out.push (row ("master/" ++ id) check)
  return out

end Clannad.Verify.MenuContinuations
