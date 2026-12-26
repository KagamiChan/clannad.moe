import Clannad.Solver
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
  -- Only a consumed answer permits a new automatic segment. Between
  -- answers reject both repeated control and unmatched recursive calls.
  let mut seen : Clannad.Solver.PendingCalls := {}
  repeat
    let pos ← state.cursor
    seen ← Clannad.Solver.rememberControl seen pos state.stack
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
      seen := {}
      visits := visits.push ({cursor := pos, action := some action} : Clannad.Observation)
    | .test expr _ =>
      let pass := expr.eval state.regs != 0
      let side := if pass then "True" else "False"
      arms := arms.push s!"{loc.scene}+{loc.pc}:{side}"
      visits := visits.push {cursor := pos, branch := some (expr, pass)}
    | .ret => guard (!state.stack.isEmpty)
    | _ => pure ()
    actions := actions.push action
    state ← Clannad.transition model.program state action
  none

end Steam
