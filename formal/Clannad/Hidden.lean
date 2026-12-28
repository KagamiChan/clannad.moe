import Clannad.HiddenOutcome
import Clannad.HiddenDispatch
import Clannad.QuizRetry
import Clannad.Verify
import Clannad.ReadFlow

namespace Clannad.Verify
open Solver

structure Arm where
  path : Path
  decisions : List (Cursor × Nat) := []
  /-- Instructions from the requested ending marker through return to the title. -/
  suffix : Option (List Cursor) := none
  deriving Inhabited

inductive ArmStop where
  | title
  | cursors (sites : List Cursor)
  | scenes (ids : List Nat)

def ArmStop.matches (stop : ArmStop) (s : State) : Bool := match stop with
  | .title => s.cursor.isNone
  | .cursors sites => s.cursor.any sites.contains
  | .scenes ids => s.cursor.any fun pos => ids.contains pos.scene

def ArmStop.room (stop : ArmStop) (pos : Cursor) (count : Nat) : Nat :=
  match stop with
  | .cursors sites => sites.foldl (fun n site =>
      if site.scene == pos.scene && pos.pc < site.pc then min n (site.pc-pos.pc) else n) count
  | _ => count

def Arm.afterNarrations (arm : Arm) (pos : Cursor) (count : Nat) (endingMarker : Option Cursor) : Arm := Id.run do
  let marker := endingMarker.filter fun m =>
    m.scene == pos.scene && pos.pc ≤ m.pc && m.pc < pos.pc+count
  let mut suffix := if marker.isSome then some [] else arm.suffix
  if let some tail := suffix then
    let first := (marker.getD pos).pc
    suffix := some <| (List.range (pos.pc+count-first)).foldl
      (fun xs i => {pos with pc := first+i} :: xs) tail
  return {arm with path := arm.path.afterNarrations pos count,suffix}

private abbrev PendingArm := Arm × RunProgress

/-- Push every child arm for one instruction, in the original order. -/
private def armChildren (p : Program) (endingMarker : Option Cursor) (pos : Cursor) (arm : Arm)
    (progress : RunProgress) : List Action → List PendingArm → R (List PendingArm)
  | [], pending => .ok pending
  | a :: rest, pending =>
    match arm.path.step p a with
    | none => .error "illegal branch during hidden menu traversal"
    | some path =>
      let history := match a with | .choose i => (pos,i)::arm.decisions | _ => arm.decisions
      let trace := if some pos == endingMarker then some [pos] else arm.suffix.map (pos :: ·)
      match progress.step pos arm.path.state.stack a path.state.cursor false with
      | none => .error "cyclic control in a hidden branch"
      | some more => armChildren p endingMarker pos arm progress rest ((⟨path,history,trace⟩,more) :: pending)

/-- Explicit tail-recursive worklist for `walkArms`. Every branch ends in a
direct recursive call, so the generated loop does not grow the native stack. -/
private partial def walkArmsLoop (p : Program) (stop : ArmStop) (endingMarker : Option Cursor)
    (pending : List PendingArm) (done : Array Arm) : R (Array Arm) :=
  match pending with
  | [] => if done.isEmpty then .error "no terminating branch" else .ok done
  | (arm,progress) :: rest =>
    let s := arm.path.state
    if stop.matches s then
      if checkWitness p ⟨{names := s.names},expand arm.path.moves,s⟩ then
        walkArmsLoop p stop endingMarker rest (done.push arm)
      else .error "unreplayable hidden branch"
    else
      match s.cursor with
      | none => .error "unexpected title before the downstream observation"
      | some pos =>
        let count := stop.room pos (p.narrationRoom pos)
        if count > 0 then
          walkArmsLoop p stop endingMarker
            ((arm.afterNarrations pos count endingMarker,progress.skip count) :: rest) done
        else
          match p.fetch pos with
          | none => .error "unexpected EOF in a hidden branch"
          | some ins =>
            -- A menu with no options has no legal continuation. Dropping it
            -- would silently shrink the enumerated arm set instead of failing.
            let actions? : Option (List Action) := match ins.op with
              | .menu _ options =>
                if options.size == 0 then none
                else some ((List.range options.size).map Action.choose)
              | .dialog _ => some [.answer true,.answer false]
              | _ => some [.advance]
            match actions? with
            | none => .error "hidden menu has no options"
            | some actions =>
              match armChildren p endingMarker pos arm progress actions rest with
              | .error e => .error e
              | .ok nextPending => walkArmsLoop p stop endingMarker nextPending done

/-- Each branch carries its own descent and cycle history. A failed branch
invalidates the whole enumeration, including already completed siblings. -/
def walkArms (p : Program) (start : Path) (stop : ArmStop)
    (endingMarker : Option Cursor := none) : R (Array Arm) :=
  walkArmsLoop p stop endingMarker [(⟨start,[],none⟩,RunProgress.start start.state.cursor start.state.stack)] #[]

abbrev ArmReplay := Path → ArmStop → Option Cursor → R (Array Arm)

def misaeArmsAt (p : Program) (root : Path) (arms : ArmReplay := fun start stop marker => walkArms p start stop marker) : R (Array Arm) := do
  let tailStart ← atLine p 7500 4289
  let badReturn ← atLine p 7500 4351
  let success ← atLine p 7500 7985
  let runs ← arms root .title (some tailStart)
  let mut bad := none
  let mut words : Std.HashSet (List Nat) := {}
  for arm in runs do
    let input := (arm.decisions.map Prod.snd).reverse
    unless input.length == 3 && !words.contains input do throw "invalid three-menu sequence"
    words := words.insert input
    let some suffix := arm.suffix | throw "missing Misae ending fork"
    if input == [0,0,0] then
      unless suffix.contains success && arm.path.state.regs.read ⟨.g,13⟩ == 1 do throw "Misae clear lost"
    else
      unless suffix.head? == some badReturn && arm.path.state.regs.read ⟨.g,13⟩ == 0 do
        throw "unexpected Misae ending"
      let ending := (suffix,arm.path.state)
      if bad.any (· != ending) then throw "Misae bad ending trace or title store differs"
      bad := some ending
  unless words.size == 27 do throw "missing three-menu sequence"
  return runs

private def quizBindings (p : Program) (c : Catalog) (table : Guide.Menus)
    (steps : Array (Cursor × Nat)) : R Unit := do
  let some owner := c.nodes["misae_0020"]?
    | throw "missing misae_0020 for shrinkingQuiz verification"
  let some quiz := owner.shrinkingQuiz
    | throw "misae_0020 is missing shrinkingQuiz declaration"
  unless quiz.menus.size == 3 && quiz.winningChoices.size == 3 && quiz.wrongChoices.size == 2 do
    throw "misae_0020 shrinkingQuiz must declare 3 menus, 3 winningChoices, and 2 wrongChoices"
  unless steps.size == 3 do throw "winning shrinkingQuiz arm did not record 3 menu decisions"
  for i in [0:3] do
    let menuId := quiz.menus[i]!
    let winId := quiz.winningChoices[i]!
    let (cursor, choiceIdx) := steps[i]!
    let some binding := table.bindings.find? (fun m => m.role == "live-choice" && m.parentId == menuId)
      | throw s!"missing live-choice menu binding for shrinkingQuiz menu {menuId}"
    let sc ← sceneId binding.scene
    let expectedCursor ← atLine p sc binding.menuLine
    unless expectedCursor == cursor do
      throw s!"shrinkingQuiz menu {menuId} cursor mismatch"
    let some choice := binding.choices.find? (fun opt => opt.index == choiceIdx)
      | throw s!"shrinkingQuiz menu {menuId} missing choice index {choiceIdx}"
    unless choice.nodeId == some winId do
      throw s!"shrinkingQuiz winning choice mismatch at {menuId}: expected {choice.nodeId.getD "<none>"}, got {winId}"
  let some firstBinding := table.bindings.find? (fun m => m.role == "live-choice" && m.parentId == quiz.menus[0]!)
    | throw "missing first shrinkingQuiz menu binding"
  unless quiz.wrongChoices[0]! != quiz.wrongChoices[1]! do throw "duplicate shrinkingQuiz wrongChoice"
  for wrongId in quiz.wrongChoices do
    unless wrongId != quiz.winningChoices[0]! &&
        firstBinding.choices.any (fun opt => opt.nodeId == some wrongId) do
      throw s!"shrinkingQuiz wrongChoice {wrongId} is not a non-winning option of {quiz.menus[0]!}"
  let some goodNode := c.nodes[quiz.goodEnding]? | throw s!"missing shrinkingQuiz goodEnding {quiz.goodEnding}"
  let some badNode := c.nodes[quiz.badEnding]? | throw s!"missing shrinkingQuiz badEnding {quiz.badEnding}"
  let success ← atLine p 7500 7985
  let badReturn ← atLine p 7500 4351
  let goodGoals := c.goals[quiz.goodEnding]?.getD #[]
  let badGoals := c.goals[quiz.badEnding]?.getD #[]
  unless goodNode.kind == "quit" && !goodGoals.isEmpty && goodGoals.all (·.cursor == success) &&
      success == Quiz.result true do
    throw s!"shrinkingQuiz goodEnding {quiz.goodEnding} does not match proven success cursor"
  unless badNode.kind == "quit" && !badGoals.isEmpty && badGoals.all (·.cursor == badReturn) &&
      badReturn == Quiz.result false do
    throw s!"shrinkingQuiz badEnding {quiz.badEnding} does not match proven bad return cursor"

/-- Check all physical question bindings independently of collected paths. -/
def certifyQuiz (p : Program) (c : Catalog) (table : Guide.Menus) : R Unit := do
  let steps := (Quiz.picks 0 0 0).map fun (pc,i) => (Cursor.mk 7500 pc,i)
  quizBindings p c table steps.toArray
  let hidden := table.hidden.filter fun m => (sceneId m.scene).toOption == some 7500
  let expected := Quiz.second.tail ++ Quiz.third.tail
  unless hidden.size == expected.length do throw "wrong hidden quiz inventory"
  for pc in expected do
    let some ⟨line,.menu _ opts⟩ := p.fetch ⟨7500,pc⟩ | throw s!"missing quiz prompt at {pc}"
    let #[m] := hidden.filter (·.menuLine == line) | throw s!"missing or repeated quiz line {line}"
    unless (← atLine p 7500 line) == ⟨7500,pc⟩ && m.scriptMenuId == scriptKey 7500 line && exactOptions opts m.choices do
      throw s!"incorrect hidden quiz choices at {line}"
  unless Quiz.check p do throw "uncertified quiz dispatch or ending"
  unless Quiz.bridge p do throw "uncertified Misae clear, achievement or title settlement"

/-- Match the remaining hidden prompts against the physical dispatch
certificate. The quiz inventory is checked separately by certifyQuiz. -/
def certifyHiddenDispatch (p : Program) (table : Guide.Menus) : R Unit := do
  let hidden := table.hidden.filter fun m => (sceneId m.scene).toOption != some 7500
  unless hidden.size == HiddenDispatch.routes.length do throw "wrong hidden continuation inventory"
  for r in HiddenDispatch.routes do
    let sc := r.start.scene
    let some ⟨line,.menu _ opts⟩ := p.fetch r.start | throw s!"missing prompt at {repr r.start}"
    let #[m] := hidden.filter fun h => (sceneId h.scene).toOption == some sc && h.menuLine == line
      | throw s!"missing or repeated hidden menu {sc}:{line}"
    unless (← atLine p sc line) == r.start && m.scriptMenuId == scriptKey sc line &&
        exactOptions opts m.choices do throw s!"incorrect hidden choices at {sc}:{line}"
  unless (← atLine p 555 20) == ⟨555,5⟩ && ((p.fetch ⟨555,5⟩).map Instr.op matches some (.menu ..)) &&
      (p.fetch ⟨420,126⟩).map Instr.op == some (.call 555 0) do throw "invalid gamebook restart or caller"
  unless HiddenDispatch.check p do throw "uncertified hidden menu dispatch or continuation"

def checkMisaeShrinkingQuiz (p : Program) (c : Catalog) (table : Guide.Menus)
    (arms : Array Arm) : R Unit := do
  let some winningArm := arms.find? fun arm => (arm.decisions.map Prod.snd).reverse == [0, 0, 0]
    | throw "missing [0,0,0] winning arm for shrinkingQuiz"
  let steps := winningArm.decisions.reverse.toArray
  quizBindings p c table steps
  unless winningArm.suffix.any (·.contains (Quiz.result true)) do
    throw "shrinkingQuiz winning arm missed success"
  let losingArms := arms.filter fun arm => (arm.decisions.map Prod.snd).reverse != [0, 0, 0]
  unless !losingArms.isEmpty && losingArms.all (fun arm => arm.suffix.any (·.head? == some (Quiz.result false))) do
    throw "shrinkingQuiz losing arm missed bad return"

def bookArmsAt (p : Program) (root : Path) (arms : ArmReplay := fun start stop marker => walkArms p start stop marker) : R (Array Arm) := do
  let retry ← atLine p 555 20
  let some caller := root.state.stack.head? | throw "gamebook has no return continuation"
  let runs ← arms root (.cursors [retry,caller]) none
  for arm in runs do
    match arm.decisions.map Prod.snd with
    | [0] => unless arm.path.state.cursor == some retry && arm.path.state.stack == root.state.stack do throw "retry did not restart the book"
    | [1] => unless arm.path.state.cursor == some caller && arm.path.state.stack == root.state.stack.tail do throw "exit did not return to caller"
    | _ => throw "unexpected gamebook input"
  unless runs.size == 2 do throw "missing gamebook branch"
  -- The pair must be exactly {0,1}: two copies of one arm are not two outcomes.
  let inputs := runs.map fun arm => arm.decisions.map Prod.snd
  unless inputs.any (· == [0]) && inputs.any (· == [1]) do
    throw "gamebook arms did not choose both options 0 and 1"
  return runs

structure HiddenJoin where
  position : Nat × Nat
  nextMenu : Nat × Nat

def localJoins : List HiddenJoin := [
  ⟨(424,249),(424,989)⟩, ⟨(425,1663),(426,271)⟩, ⟨(425,1758),(426,271)⟩,
  ⟨(4418,532),(4418,855)⟩, ⟨(4418,576),(4418,855)⟩]

def localObservers (c : Catalog) : ReadFlow.Observers := Id.run do
  let goals := c.goals.toList.flatMap (fun (_,os) => os.toList)
  let mut obs : ReadFlow.Observers := {}
  for o in goals do
    let exprs := (o.branch.toList ++ o.scope.toList).map Prod.fst
    obs := obs.insert o.cursor ((obs[o.cursor]?.getD #[]) ++ exprs.toArray)
  return obs

def localAgreement (p : Program) (graph : Graph) (c : Catalog) (j : HiddenJoin) (arms : Array Arm) : R Unit := do
  -- Comparing a single arm with itself proves nothing; the local claim is that
  -- two different branches agree on every read the continuation can observe.
  unless arms.size >= 2 do throw "local comparison needs at least two arms"
  let some first := arms[0]? | throw "missing local comparison"
  let merged := first.path.state
  let obs := localObservers c
  let mut done : List (Slot × Int × Int) := []
  for arm in arms do
    let s := arm.path.state
    unless merged.cursor == s.cursor && merged.stack == s.stack && merged.syscomEnabled == s.syscomEnabled &&
        merged.names == s.names do throw "branches have different continuations at the next observation"
    for k in ((merged.regs ++ s.regs).map Prod.fst).eraseDups do
      let x := merged.regs.read k
      let y := s.regs.read k
      if x != y && !done.contains (k,x,y) then
        unless ReadFlow.check p graph obs k x y (s.cursor.toList ++ s.stack) do
          throw s!"{j.position}: future reads can distinguish {repr k} ({x} / {y})"
        done := (k,x,y)::done

def partnerArmsAt (p : Program) (site : GameMenu) (variant : Guide.Variant) (root : Path) (arms : ArmReplay := fun start stop marker => walkArms p start stop marker) : R (Array Arm) := do
  let runs ← arms root (.scenes [6445,6501]) none
  unless runs.size == 2 do throw s!"{variant.id}: expected two shot outcomes"
  for arm in runs do
    let [(pos,i)] := arm.decisions | throw s!"{variant.id}: unexpected shot sequence"
    -- Only the declared two-arm pair is legal. A larger index would silently
    -- reuse the 6501 route and must not stand in for arm 1.
    unless i == 0 || i == 1 do throw s!"{variant.id}: final shot {i} is outside the declared pair"
    unless pos == site.cursor && arm.path.state.cursor == some ⟨if i == 0 then 6445 else 6501,0⟩ do
      throw s!"{variant.id}: final shot {i} dispatched to a different route"
  -- Both final shots must be present; two copies of one shot prove only one arm.
  let shots := runs.map fun arm => arm.decisions.map Prod.snd
  unless shots.any (· == [0]) && shots.any (· == [1]) do
    throw s!"{variant.id}: arms did not dispatch both final shots 0 and 1"
  return runs

/-- Match the physical roster prompt and recruitment site independently
of any replayed lineup. -/
def partnerBinding (p : Program) (c : Catalog) (m : Guide.Menu) : Bool := Id.run do
  let variants := m.variants.getD #[]
  let roster := [("tomoyo",6428,1683),("yoshino",6430,1124),("misae",6428,4288),
    ("akio",6430,3289),("kyou",6428,2137)]
  unless m.scriptMenuId == scriptKey 6430 4376 && (sceneId m.scene).toOption == some 6430 &&
      m.menuLine == 4376 && variants.size == roster.length && roster.length == HiddenOutcome.shots.length &&
      HiddenOutcome.partner p do return false
  for ((id,sc,line),pc) in roster.zip HiddenOutcome.shots do
    let #[v] := variants.filter (·.id == id) | return false
    let .ok recruit := atLine p sc line | return false
    let some ⟨atMenu,.menu _ opts⟩ := p.fetch ⟨6430,pc⟩ | return false
    unless (sitesFor c v.partnerNodeId).any (·.site.cursor == recruit) &&
        v.active == (atMenu == m.menuLine) && opts.size == 2 && exactOptions opts v.choices do return false
  return true

def localBinding (p : Program) (graph : Graph) (obs : ReadFlow.Observers)
    (table : Guide.Menus) (j : HiddenJoin) : Bool := Id.run do
  let .ok src := atLine p j.position.1 j.position.2 | return false
  let .ok dst := atLine p j.nextMenu.1 j.nextMenu.2 | return false
  let [spec] := HiddenOutcome.joins.filter (fun r => r.src == src && r.dst == dst) | return false
  let key := scriptKey j.position.1 j.position.2
  -- April 24 is now a displayed live choice. Its local comparison still
  -- applies when the route continues to the second prompt.
  let hidden := (table.hidden.filter (·.scriptMenuId == key)).map fun m => (m.scene,m.menuLine,m.choices)
  let live := (table.bindings.filter (·.scriptMenuId == key)).map fun m => (m.scene,m.menuLine,m.choices)
  let #[(scene,line,choices)] := hidden ++ live | return false
  let some (.menu _ opts) := (p.fetch src).map Instr.op | return false
  return (sceneId scene).toOption == some j.position.1 && line == j.position.2 && exactOptions opts choices &&
    ((p.fetch dst).map Instr.op matches some (.menu ..)) && HiddenOutcome.agreement p graph obs spec

end Clannad.Verify
