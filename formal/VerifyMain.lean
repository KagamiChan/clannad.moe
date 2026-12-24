import Clannad.GuideLoader
import Clannad.Verify.Diagnose

open Clannad Generated Verify

private def withGuide (dataDir : System.FilePath)
    (run : Array Guide.Section → Guide.Menus → Guide.SkipCauses → Guide.SaveData → IO Unit) : IO Unit := do
  let (sections, table, skipCauses, saveData) ← loadGuide dataDir
  run sections table skipCauses saveData

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit :=
  match args with
  | ["diff",left,right] => diffReports left right
  | ["diagnose",kind,id] => withGuide "../data" fun sections table skipCauses saveData =>
    diagnose Generated.program kind id {} sections table (some skipCauses) (some saveData)
  | ["diagnose",kind,id,"--corpus",file] => withGuide "../data" fun sections table skipCauses saveData =>
    diagnose Generated.program kind id {corpus := some file} sections table (some skipCauses) (some saveData)
  | ["query","--from",n] => withGuide "../data" fun sections table _ _ => query Generated.program [n] sections table
  | ["query","--from",n,"--to",m] => withGuide "../data" fun sections table _ _ => query Generated.program [n,m] sections table
  | ["--batch-mutations",manifest,"--corpus",corpus]
  | ["--corpus",corpus,"--batch-mutations",manifest] =>
    verifyBatchMutations Generated.program manifest corpus loadGuide
  | _ => do
    let opts ← IO.ofExcept (parseOptions args)
    withGuide opts.dataDir fun sections table skipCauses saveData =>
      verifyAll Generated.program opts sections table (some skipCauses) (some saveData)
