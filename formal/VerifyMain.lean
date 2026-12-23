import Clannad.GuideLoader
import Clannad.Verify.Diagnose

open Clannad Generated Verify

private def withGuide (run : Array Guide.Section → Guide.Menus → IO Unit) : IO Unit := do
  let (sections, table) ← loadGuide "../data"
  run sections table

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit :=
  match args with
  | ["diff",left,right] => diffReports left right
  | ["diagnose",kind,id] => withGuide fun sections table => diagnose Generated.program kind id {} sections table
  | ["diagnose",kind,id,"--corpus",file] => withGuide fun sections table =>
    diagnose Generated.program kind id {corpus := some file} sections table
  | ["query","--from",n] => withGuide (query Generated.program [n])
  | ["query","--from",n,"--to",m] => withGuide (query Generated.program [n,m])
  | _ => do
    let opts ← IO.ofExcept (parseOptions args)
    withGuide (verifyAll Generated.program opts)
