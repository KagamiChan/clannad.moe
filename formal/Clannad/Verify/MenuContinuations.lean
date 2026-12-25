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
private def advance (p : Program) (start : State) (stops : Array Cursor) : Check State := do
  let mut s := start
  for _ in [:10000] do
    let some pos := s.cursor | throw (.error "returned to title before the expected continuation")
    if stops.contains pos || (menuShape p pos).isSome then return s
    let some next := transition p s .advance |
      throw (.gap s!"automatic continuation interrupted at {repr pos}")
    s := next
  throw (.gap "automatic continuation exceeded the replay budget")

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
  let roots ← points db pos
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

private def isVisited (s : State) (flags : List Slot) : Bool :=
  flags.all (fun flag => s.regs.read flag == 1)

private def search (p : Program) (db : Corpus) (nodes : Std.HashMap String Guide.Node)
    (menus : Std.HashMap String Cursor) (ch : Guide.Section) (menu : Guide.Menu)
    (pos : Cursor) (returns : Array Guide.Node) (loops : Std.HashSet (Cursor × Nat)) : Check String := do
  let some rooms := nodes[menu.parentId]?.bind (·.searchRooms) |
    throw (.error "search returns have no room inventory")
  let flags ← roomFlags p nodes rooms
  unless returns.size == rooms.size && !returns.isEmpty do
    throw (.error "the search needs one return per room")
  let mut common : Option (Cursor × String) := none
  let mut exhausted := false
  let mut repeated := false
  for n in returns do
    let #[edge] := ch.edges.filter (·.fromId == n.id) |
      throw (.error s!"{n.id}: expected one exit after exhaustion")
    let exits ← ((nodes[edge.to]?.bind (·.scriptPoints)).getD #[]).mapM fun pt => site p pt.scene pt.line
    let sources := n.scriptPoints.getD #[]
    if exits.isEmpty || sources.isEmpty then throw (.error s!"{n.id}: missing search return or exit")
    for pt in sources do
      let src ← site p pt.scene pt.line
      let some (.go pc) := (p.fetch src).map Instr.op | throw (.error s!"{n.id}: expected a loop jump")
      let gate : Cursor := ⟨src.scene,pc⟩
      if common.any (· != (gate,edge.to)) || (← checkRooms p gate flags) != pos then
        throw (.error s!"{n.id}: search returns disagree on the exhaustion guard, menu or exit")
      common := some (gate,edge.to)
      for cp in db.pool[src]?.getD #[] do
        let done := isVisited cp.path.state flags
        let next ← advance p cp.path.state exits
        unless (if done then next.cursor.any exits.contains else next.cursor == some pos) do
          throw (.error s!"{n.id}: VM search continuation disagrees with visited rooms")
        exhausted := exhausted || done
        repeated := repeated || !done
  unless exhausted && repeated do throw (.gap "need both exhausted and continuing search replays")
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
    let mut retried := false
    let mut continued := false
    for cp in ← points db pos do
      let done := isVisited cp.path.state subFlags
      let next ← advance p (← choose p cp.path.state opt.index) #[]
      unless next.cursor == some (if done then pos else forward) do
        throw (.error s!"{id}: retry disagrees with VM at trace {cp.hit.trace}")
      retried := retried || done
      continued := continued || !done
    unless retried && continued do throw (.gap s!"{id}: missing one side of the retry")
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
  let mut count := 0
  for m in table.bindings do
    unless m.role == "live-choice" do continue
    let some opt := m.choices.find? (·.nodeId == some n.id) | continue
    for cp in ← points db (← site p m.scene m.menuLine) do
      let next ← advance p (← choose p cp.path.state opt.index) #[]
      unless next.cursor == some dst do throw (.error "option does not return to the declared menu")
      count := count + 1
  for pt in n.scriptPoints.getD #[] do
    for cp in ← points db (← site p pt.scene pt.line) do
      let next ← advance p cp.path.state #[]
      unless next.cursor == some dst do throw (.error "first decision is not the declared return menu")
      count := count + 1
  if count == 0 then throw (.gap "no reachable menu return")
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
  let some root := db.pool[pos]?.bind (·[0]?) | return false
  let mut targets := #[]
  for opt in menu.choices do
    let .ok s := choose p root.path.state opt.index | continue
    let .ok next := advance p s #[⟨pos.scene,pc⟩] | continue
    if smaller.any (fun h => (atLine p pos.scene h.menuLine).toOption == next.cursor) &&
        !targets.contains next.cursor then
      targets := targets.push next.cursor
      if targets.size == 2 then return true
  return false

def findings (p : Program) (book : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (menus : Std.HashMap String Cursor) (loops : Std.HashSet (Cursor × Nat)) : Array Finding := Id.run do
  let mut out := #[]
  for ch in book do
    let nodes := Std.HashMap.ofList (ch.nodes.toList.map fun n => (n.id,n))
    let mut returns : Std.HashMap String (Array Guide.Node) := {}
    for n in ch.nodes do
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
      let some pos := menus[m.parentId]? | continue
      let opts := (optionIds m).filterMap (fun id => nodes[id]?)
      if opts.any (·.returnsToReducedMenu.isSome) || reachesReduced p db table pos m then
        out := out.push (row ("reduced/" ++ m.parentId) (reduced p db table nodes m pos))
      if returns.contains m.parentId || (nodes[m.parentId]?.bind (·.searchRooms)).isSome ||
          opts.any (·.retryAfter.isSome) then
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
      unless (panel && !m.choices.any (·.outcome.isSome)) ||
          opts.any (fun n => n.jumps.any fun j => j.kind == .retry && j.retry.isNone) do continue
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
