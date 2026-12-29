import Clannad.Guide
import Lean.Data.Json.Parser

namespace Clannad
open Lean Guide

private structure Physical where
  promptSource : Option PromptSource := none
  scene : String
  menuLine : Nat
  choices : Array Choice
  variants : Option (Array Variant) := none
  visibility : Option String := none
  sectionId : Option String := none
  deriving FromJson

private structure Binding where
  promptSource : Option PromptSource := none
  promptId : Option String := none
  scriptMenuId : String
  role : String
  parentId : String
  choiceNodes : Array (Option String)
  alternateScriptMenuIds : Option (Array String) := none
  scope : Option ScriptGuard := none
  additionalScope : Option (Array ScriptGuard) := none
  dateWrites : Option (Array SourceLine) := none
  round : Option Round := none
  availability : Option ConditionFormula := none
  availabilityGuards : Option (Array AvailabilityGuard) := none
  deriving FromJson

private def bindChoices (key : String) (choices : Array Choice) (b : Binding) :
    Except String (Array Choice) := do
  unless choices.size == b.choiceNodes.size do throw s!"{key}: choice binding count mismatch"
  choices.mapM fun c => do
    let some node := b.choiceNodes[c.index]? | throw s!"{key}: invalid choice index {c.index}"
    return {c with nodeId := node}

private def decodeMenus (doc : Json) : Except String Menus := do
  unless (← doc.getObjValAs? Nat "schemaVersion") == 2 do throw "unsupported menu schema"
  let table ← doc.getObjValAs? (RBMap String Physical compare) "menus"
  let bindings ← doc.getObjValAs? (Array Binding) "bindings"
  let prompts ← doc.getObjValAs? (RBMap String (Array AlternatePrompt) compare) "alternatePrompts"
  let mut used : Std.HashSet String := {}
  let mut result : Menus := {}
  let mut alternates : Std.HashMap String Binding := {}
  let mut visible : Std.HashSet String := {}
  for b in bindings do
    let key := b.scriptMenuId
    let some m := table.find? key | throw s!"missing physical menu {key}"
    unless m.visibility.isNone do throw s!"{key}: expected visible menu"
    unless b.availability.isSome == b.availabilityGuards.isSome &&
        b.availabilityGuards.all (fun gs => !gs.isEmpty) do
      throw s!"{key}: missing availability or guards"
    unless b.promptId.isSome == b.promptSource.isSome do throw s!"{key}: incomplete prompt override"
    let some source := m.promptSource | throw s!"{key}: missing prompt source"
    let source := b.promptSource.getD source
    used := used.insert source.serial
    visible := visible.insert key
    let menu : Menu := {
      scriptMenuId := key, parentId := b.parentId, role := b.role,
      scene := m.scene, menuLine := m.menuLine, choices := ← bindChoices key m.choices b,
      promptSource := some source, variants := m.variants, scope := b.scope, additionalScope := b.additionalScope,
      dateWrites := b.dateWrites, round := b.round, availability := b.availability,
      availabilityGuards := b.availabilityGuards, alternatePrompts := prompts.find? source.serial }
    result := {result with bindings := result.bindings.push menu}
    for alt in b.alternateScriptMenuIds.getD #[] do
      unless b.role == "live-choice" && table.contains alt && !alternates.contains alt do
        throw s!"{alt}: invalid alternate for {key}"
      alternates := alternates.insert alt b
  for (serial,alts) in prompts.toList do
    unless used.contains serial && !alts.isEmpty do throw s!"{serial}: unbound or empty alternate prompts"
  for (key,m) in table.toList do
    if visible.contains key then
      if alternates.contains key then throw s!"{key}: alternate has its own visible binding"
      continue
    unless m.visibility == some "hidden" do throw s!"{key}: missing visible binding"
    let b := alternates[key]?
    unless b.isSome != m.sectionId.isSome do throw s!"{key}: expected alternate binding or owning section"
    let choices ← match b with
      | some binding => bindChoices key m.choices binding
      | none => pure m.choices
    result := {result with hidden := result.hidden.push {
      sectionId := m.sectionId, parentId := b.map (·.parentId), scriptMenuId := key,
      scene := m.scene, menuLine := m.menuLine, choices }}
  let nodes ← doc.getObjValAs? (RBMap String Json compare) "nodes"
  for (node,value) in nodes.toList do
    if let .ok target := value.getObjVal? "returnMenuId" then
      result := {result with returnMenus := result.returnMenus.insert node (← fromJson? target)}
    if let .ok refs := value.getObjVal? "menuRefs" then
      let refs : Array String ← fromJson? refs
      unless refs.all visible.contains do throw s!"{node}: missing referenced menu"
      result := {result with refs := result.refs.insert node refs}
    if let .ok availJson := value.getObjVal? "availability" then
      let availability : ConditionFormula ← fromJson? availJson
      let guards ← value.getObjValAs? (Array AvailabilityGuard) "availabilityGuards"
      if guards.isEmpty then throw s!"{node}: missing availability guards"
      let target : Option String ← match value.getObjVal? "availabilityTarget" with
        | .ok t => some <$> fromJson? t
        | .error _ => pure none
      let restoreCandidate ← (value.getObjVal? "restoreCandidate").toOption.mapM fromJson?
      unless restoreCandidate.isSome == ((value.getObjValAs? String "availabilityRole").toOption == some "side-effect") do
        throw s!"{node}: invalid candidate restoration"
      result := {result with nodeAvailability := result.nodeAvailability.insert node {
        availability, guards, target, restoreCandidate }}
  return result

private def loadFiles {α : Type} (dir : System.FilePath) (decode : Json → Except String α) : IO (Array α) := do
  let files ← dir.walkDir
  let paths := (files.filter (·.extension == some "json")).qsort (·.toString < ·.toString)
  paths.mapM fun path => do
    let input ← IO.FS.readFile path
    let result := do
      let doc ← Json.parse input
      unless (← doc.getObjValAs? Nat "schemaVersion") == 2 do throw "unsupported schema"
      decode doc
    IO.ofExcept (result.mapError fun e => s!"{path}: {e}")

def Guide.SaveEvent.hasFlags (ev : SaveEvent) : Bool :=
  (ev.both.isSome || ev.realLive.isSome) &&
    !ev.both.any (·.isEmpty) && !ev.realLive.any (·.isEmpty)

def loadGuide (dataDir : System.FilePath) :
    IO (Array Guide.Section × Guide.Menus × Guide.SkipCauses × Guide.SaveData) := do
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (dataDir / "manifest.json")))
  let assets ← IO.ofExcept (manifest.getObjVal? "assets")
  let marks ← IO.ofExcept (assets.getObjValAs? (Array String) "eventMarks")
  let links ← IO.ofExcept (assets.getObjValAs? OptionLinks "optionLinks")
  unless marks == eventMarkNames do
    throw (IO.userError s!"manifest.assets.eventMarks must match the verifier slot order {eventMarkNames}")
  let file := dataDir / "menus.json"
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let skipFile := dataDir / "skip-causes.json"
  let skipDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile skipFile))
  let skipCauses ← IO.ofExcept ((fromJson? (α := SkipCauses) skipDoc).mapError fun e => s!"{skipFile}: {e}")
  let achFile := dataDir / "steam-achievements.json"
  let achDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile achFile))
  let achievements ← IO.ofExcept ((fromJson? (α := Array SteamAchievement) achDoc).mapError fun e => s!"{achFile}: {e}")
  let bindingsFile := dataDir / "save-bindings.json"
  let bindingsDoc ← IO.ofExcept (Json.parse (← IO.FS.readFile bindingsFile))
  for clear in ← IO.ofExcept (bindingsDoc.getObjVal? "clears" >>= Json.getArr?) do
    if (clear.getObjValAs? String "kind").toOption == some "orb" && (clear.getObjVal? "endings").isOk then
      throw (IO.userError s!"{bindingsFile}: orb endings are derived from clearAwards")
  let bindings ← IO.ofExcept ((fromJson? (α := SaveBindings) bindingsDoc).mapError fun e => s!"{bindingsFile}: {e}")
  for ev in bindings.events do
    unless ev.hasFlags do throw (IO.userError s!"{bindingsFile}: missing or empty flags for {ev.key}")
    for f in ev.both.getD #[] ++ ev.realLive.getD #[] do
      if achievements.any (·.flag == f) then
        throw (IO.userError s!"{bindingsFile}: {ev.key} uses Steam achievement G[{f}]")
  let table ← IO.ofExcept (decodeMenus doc)
  return (← loadFiles (dataDir / "sections") fromJson?, {table with optionLinks := some links}, skipCauses, ⟨achievements, bindings⟩)

end Clannad
