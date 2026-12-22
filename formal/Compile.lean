import Compiler.Emit
import Compiler.Audit

def main (args : List String) : IO Unit := do
  let dir :: rest := args | throw (IO.userError "compile-source DIR [--check]")
  unless rest == [] || rest == ["--check"] do throw (IO.userError "compile-source DIR [--check]")
  let p ← Compiler.compile dir
  Compiler.audit dir p
  let root : System.FilePath := "Clannad/Generated"
  let output := Compiler.emitProgram p
  if rest.isEmpty then
    Compiler.writeEmitted root output
  else
    Compiler.checkEmitted root output
  IO.println s!"{p.scenes.size} scenes ({output.shards.size} shards), {p.nameProfiles.size} realizable name profiles"
