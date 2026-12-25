import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace AxiomAudit
open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[``propext, ``Quot.sound, ``Classical.choice]

private def isAuditedModule (prefixes : List Name) (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some modIdx =>
    let modName := env.header.moduleNames[modIdx.toNat]!
    prefixes.any (·.isPrefixOf modName)
  | none => false

private def auditEnv (roots : List Name) (selected : Environment → Name → Bool)
    : CommandElabM (Nat × Nat × Nat) := do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let checkTarget (state : CollectAxioms.State) (name : Name) :
      CommandElabM CollectAxioms.State := do
    let (_, state) := ((CollectAxioms.collect name).run env).run state
    unless state.axioms.all allowedAxioms.contains do
      throwError "{name}: forbidden axiom in {← collectAxioms name}"
    return state
  let mut seen : NameSet := {}
  for root in roots do
    if seen.contains root then throwError "duplicate audited root {root}"
    seen := seen.insert root
    let some info := env.find? root | throwError "missing audited root {root}"
    unless info.isTheorem do throwError "audited root is not a theorem: {root}"
    unless selected env root do throwError "root outside audited modules: {root}"
    state ← checkTarget state root
  let mut theorems := 0
  let mut declarations := 0
  for (name, info) in env.constants.toList do
    if !info.isUnsafe && selected env name then
      state ← checkTarget state name
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
  return (roots.length, theorems, declarations)

private def expectAuditError (label : String) (action : CommandElabM (Nat × Nat × Nat))
    (expectedSubstrings : List String) : CommandElabM Unit := do
  try
    let _ ← action
  catch e =>
    let msg : String ← e.toMessageData.toString
    for needle in expectedSubstrings do
      unless (msg.splitOn needle).length > 1 do
        throwError "regression test '{label}' failed with unexpected error: {msg} (missing '{needle}')"
    return
  throwError "regression test '{label}' unexpectedly succeeded"

private def runNegativeTests : CommandElabM Unit := withoutModifyingEnv do
  let trueType := mkConst ``True
  let trueIntro := mkConst ``True.intro
  let sorryTerm := mkApp2 (mkConst ``sorryAx [Level.zero]) trueType (mkConst ``Bool.false)
  let pairLeft (a b : Expr) : Expr :=
    mkApp3 (mkConst ``And.left) trueType trueType
      (mkApp4 (mkConst ``And.intro) trueType trueType a b)
  let ordinary := `AxiomsRegression.ordinary
  let cleanHelperName := `AxiomsRegression.cleanHelper
  let cleanRootName := `AxiomsRegression.cleanRoot
  let sorryLeafName := `AxiomsRegression.sorryLeaf
  let sorryThmName := `AxiomsRegression.sorryTheorem
  let customAxName := `AxiomsRegression.customAx
  let customLeafName := `AxiomsRegression.customLeaf
  let customThmName := `AxiomsRegression.customTheorem
  let decls : List Declaration := [
    .defnDecl {
      name := ordinary, levelParams := [], type := mkConst ``Nat, value := mkNatLit 3,
      hints := .abbrev, safety := .safe
    },
    .defnDecl {
      name := cleanHelperName, levelParams := [], type := trueType, value := trueIntro,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := cleanRootName, levelParams := [], type := trueType, value := mkConst cleanHelperName
    },
    .defnDecl {
      name := sorryLeafName, levelParams := [], type := trueType, value := sorryTerm,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := sorryThmName, levelParams := [], type := trueType,
      value := pairLeft (mkConst sorryLeafName) (mkConst cleanHelperName)
    },
    .axiomDecl {
      name := customAxName, levelParams := [], type := trueType, isUnsafe := false
    },
    .defnDecl {
      name := customLeafName, levelParams := [], type := trueType, value := mkConst customAxName,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := customThmName, levelParams := [], type := trueType,
      value := pairLeft (mkConst customLeafName) (mkConst cleanHelperName)
    }
  ]
  let mut env ← getEnv
  for decl in decls do
    match env.addDecl (← getOptions) decl with
    | .ok next => env := next
    | .error err => throwError "failed to build regression fixture: {err.toMessageData (← getOptions)}"
  setEnv env
  let select (ns : List Name) := fun (_ : Environment) n => ns.contains n
  expectAuditError "ordinary definition as root"
    (auditEnv [ordinary] (select [ordinary])) ["not a theorem", ordinary.toString]
  expectAuditError "duplicate theorem root"
    (auditEnv [cleanRootName, cleanRootName] (select [cleanRootName]))
    ["duplicate audited root", cleanRootName.toString]
  expectAuditError "theorem outside production modules"
    (auditEnv [cleanRootName] (isAuditedModule [`Steam])) ["outside audited modules", cleanRootName.toString]
  -- Isolate each leaf from the theorems referring to it.
  expectAuditError "proof definition using sorryAx"
    (auditEnv [] (select [sorryLeafName])) [sorryLeafName.toString, "sorryAx"]
  expectAuditError "proof definition using a custom axiom"
    (auditEnv [] (select [customLeafName])) [customLeafName.toString, customAxName.toString]
  expectAuditError "orphan axiom"
    (auditEnv [] (select [customAxName])) ["forbidden axiom", customAxName.toString]
  expectAuditError "transitive sorryAx in namespace theorem"
    (auditEnv [] (select [sorryThmName]))
    [sorryThmName.toString, "sorryAx"]
  expectAuditError "transitive custom axiom in namespace theorem"
    (auditEnv [] (select [customThmName]))
    [customThmName.toString, customAxName.toString]
  expectAuditError "transitive sorryAx in audited root"
    (auditEnv [cleanRootName, sorryThmName] (select [cleanRootName, sorryThmName]))
    [sorryThmName.toString, "sorryAx"]
  expectAuditError "missing audited root"
    (auditEnv [`AxiomsRegression.missingRoot] (fun _ _ => false))
    ["missing audited root", "AxiomsRegression.missingRoot"]

def run (prefixes roots : List Name) : CommandElabM Unit := do
  -- A production file outside the import closure would evade the sweep.
  let modules := (← getEnv).header.moduleNames
  for root in prefixes do
    for file in ← System.FilePath.walkDir root.toString do
      if file.extension == some "lean" then
        let mod := (file.withExtension "").components.foldl Name.str .anonymous
        unless modules.contains mod do throwError "audit missing production module {mod}"
  let (count, theorems, declarations) ← auditEnv roots (isAuditedModule prefixes)
  runNegativeTests
  logInfo m!"Audited {count} roots and {theorems} theorems across {declarations} non-unsafe declarations in {prefixes}."

end AxiomAudit
