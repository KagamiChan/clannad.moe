import Steam.Compile
import Steam.Terminal

namespace Steam

structure Trace where
  regs : Clannad.Store
  arms : Array String
  certificate : TerminalCertificate
  gates : List (String × Bool)
  beforeMenus : Array Clannad.Store

/-- A witness ends at the exit instruction. Each game owns its next entry. -/
def run (model : Compiled) (entry : String) (regs : Clannad.Store)
    (answers : List Answer) (target : Loc) : Option Trace := do
  let scene ← model.scenes.findIdx? (· == entry)
  let initial : Clannad.State := {cursor := some ⟨scene, 0⟩, regs}
  let mut state := initial
  let mut remaining := answers
  let mut actions := #[]
  let mut visits := #[]
  let mut arms := #[]
  let mut beforeMenus := #[]
  -- Keep the latest state at each control point. Only revisits need to
  -- hash a full store. Displaced states still exclude cycles across segments.
  let mut latest : Std.HashMap (Clannad.Cursor × List Clannad.Cursor) (Nat × Clannad.State) := {}
  let mut earlier : Std.HashSet Clannad.State := {}
  let mut segment := 0
  let mut active : List Clannad.Cursor := []
  let mut closest : Std.HashMap (Clannad.Cursor × List Clannad.Cursor × Bool) Nat := {}
  repeat
    let pos ← state.cursor
    let key := (pos,state.stack)
    if let some (last, prev) := latest[key]? then
      guard (last != segment && prev != state && !earlier.contains state)
      earlier := earlier.insert prev
    latest := latest.insert key (segment, state)
    let instr ← model.program.fetch pos
    let loc := Loc.mk (← model.scenes[pos.scene]?) instr.line
    let mut action := Clannad.Action.advance
    match instr.op with
    | .returnmenu =>
      guard (remaining.isEmpty && state.stack.isEmpty && loc == target)
      let cert := TerminalCertificate.mk scene regs visits.toList actions.toList pos
      guard (checkTerminal model.program cert)
      return ⟨state.regs, arms, cert, [], beforeMenus⟩
    | .menu .. =>
      let a :: rest := remaining | none
      guard (a.menu == loc)
      beforeMenus := beforeMenus.push state.regs
      action := .choose a.index
      remaining := rest
      latest := {}
      earlier := {}
      active := []
      segment := 0
      closest := {}
      visits := visits.push ({cursor := pos, action := some action} : Clannad.Observation)
    | .test expr _ =>
      let pass := expr.eval state.regs != 0
      -- Steam branches compare a register to a literal. Permit another
      -- traversal on a new outcome or a strict improvement towards that
      -- threshold. With bounded call depth there are finitely many keys,
      -- and each minimum can decrease only finitely often. Loops without
      -- such progress fail closed even if unrelated registers keep growing.
      if let .bin _ (.read k) (.lit n) := expr then
        let key := (pos,state.stack,pass)
        let distance := (state.regs.read k - n).natAbs
        if !(closest[key]?.any (· ≤ distance)) then
          closest := closest.insert key distance
          segment := segment + 1
      let side := if pass then "True" else "False"
      arms := arms.push s!"{loc.scene}+{loc.pc}:{side}"
      visits := visits.push {cursor := pos, branch := some (expr, pass)}
    | .call .. =>
      guard (!active.contains pos)
      active := pos :: active
    | .ret =>
      guard (!state.stack.isEmpty)
      active := active.drop 1
    | _ => pure ()
    actions := actions.push action
    state ← Clannad.transition model.program state action
  none

end Steam
