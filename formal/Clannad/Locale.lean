import Lean.Data.Json
import Clannad.Guide

namespace Clannad
open Lean

/-- One rendered menu-outcome binding. The key is kept verbatim so a report can
compare it with the declaration's `textId`; `scriptMenuId` and `serial` connect
it to a physical option without trusting the declaration that may have been
deleted or renamed. -/
structure LocaleOutcome where
  lang : String
  scriptMenuId : String
  serial : String
  textId : String
  rendered : String
  deriving Repr, Inhabited

private def decodeLocaleMenus (lang : String) (doc : Json) : Except String (Array LocaleOutcome) := do
  let values ← doc.getObjValAs? (RBMap String String compare) "values"
  let mut rows := #[]
  for (key,value) in values.toList do
    if let ["menu",menu,"choice",serial,"outcome"] := key.splitOn "." then
      rows := rows.push ⟨lang,menu,serial,key,value⟩
  return rows

/-- The reviewed trilingual wording variants, each stored once. -/
structure ReviewedVariant where
  en : String
  ja : String
  zh : String
  kind : String
  deriving Repr, Inhabited

private def reviewedVariants : Array ReviewedVariant := #[
  ⟨"Leaves the menu (quit)","いたずらをやめる","离开菜单（略去）","exit"⟩,
  ⟨"Advance / level up","進行／レベルアップ","前进/升级","advance"⟩,
  ⟨"Special prank (bread)","特殊な悪戯（パン）","特殊恶作剧（面包）","advance"⟩,
  -- Review the shared templates independently of the graph-derived arguments.
  ⟨"Gains a level until you reach Master after {minimum} successes. Choosing it again returns you to this menu.",
    "{minimum}回成功して Master になるまではレベルアップ。Master になってから選ぶとこのメニューに戻る。",
    "未达 Master 时提升一级，成功 {minimum} 次后达到 Master，再选会返回本菜单。","conditional-retry"⟩,
  ⟨"The prank fails. You return to this menu after the scene.",
    "いたずらは未達成。場面が終わるとこのメニューに戻る。",
    "这次恶作剧未完成，看完这一幕后返回本菜单。","retry"⟩,
  ⟨"If you have already tried both “{0}” and “{1}”, you return to this menu.",
    "「{0}」と「{1}」を両方選んであれば、このメニューに戻る。",
    "若已经选过「{0}」和「{1}」，则返回本菜单重新选区域。","conditional-retry"⟩]

private def ReviewedVariant.rendered (row : ReviewedVariant) (lang : String) : String :=
  match lang with
  | "en" => row.en
  | "ja" => row.ja
  | "zh" => row.zh
  | _ => ""

/-- Current reviewed option mapping: the pair (stable option serial, declared
kind) uniquely selects a variant across the reviewed menus. This is
data about the current reviewed set, not a page or cursor rule. -/
private def reviewedVariant (serial kind : String) : Option ReviewedVariant := do
  let index ← match serial, kind with
    | "04013310", "exit" | "04015080", "exit" => some 0
    | "17001030", "advance" => some 1
    | "04016300", "advance" => some 2
    | "17001020", "conditional-retry" | "17001030", "conditional-retry"
    | "17001050", "conditional-retry" => some 3
    | "17001030", "retry" | "17001040", "retry" | "17001050", "retry" => some 4
    | "18071070", "conditional-retry" => some 5
    | _, _ => none
  reviewedVariants[index]?

/-- Reviewed exact whole-string binding for the current option identity. A phrase
moved from another option is unrecognized even when its generic kind is the same. -/
def semanticOutcomeKind? (serial declaredKind lang rendered : String) :
    Option String := do
  let row ← reviewedVariant serial declaredKind
  guard (row.rendered lang == rendered)
  return row.kind

def loadLocaleLanguages (root : System.FilePath) : IO (Array String) := do
  let mut langs := #[]
  for entry in ← root.readDir do
    if ← entry.path.isDir then langs := langs.push entry.fileName
  return langs.qsort (· < ·)

def loadLocaleOutcomes (root : System.FilePath) : IO (Array LocaleOutcome) := do
  let mut rows := #[]
  for lang in ← loadLocaleLanguages root do
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / lang / "menus.json")))
    rows := rows ++ (← IO.ofExcept (decodeLocaleMenus lang doc))
  return rows

/-- A retry jump already identifies the menu. A second (forward) edge
makes the retry conditional. Derive the trigger instead of accepting an
independent, localized claim on the jump. -/
def loadMenuOutcomes (root : System.FilePath) (book : Array Guide.Section)
    (table : Guide.Menus) : IO (Guide.Menus × Array LocaleOutcome) := do
  let mut locale ← loadLocaleOutcomes root
  let mut templates := #[]
  for lang in ← loadLocaleLanguages root do
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / lang / "core.json")))
    let values ← IO.ofExcept (doc.getObjValAs? (RBMap String String compare) "values")
    templates := templates.push (lang,values)
  let mut retries : Std.HashMap String (Guide.Ref × Guide.Outcome) := {}
  for chapter in book do
    for node in chapter.nodes do
      for jump in node.jumps do
        unless jump.kind == .retry do continue
        unless jump.target.sectionId == chapter.sectionId && !retries.contains node.id do
          throw (IO.userError s!"invalid retry declaration on {node.id}")
        let forward := chapter.edges.any fun e => e.fromId == node.id && e.to != jump.target.nodeId
        let kind := if forward then "conditional-retry" else "retry"
        let key := if node.retryAfter.isSome then "routeGuide.retryRooms"
          else if forward then "routeGuide.retryLevel" else "routeGuide.retryMiss"
        retries := retries.insert node.id (jump.target,⟨kind,some key⟩)
  let mut bindings := #[]
  for menu in table.bindings do
    let mut choices := #[]
    for choice in menu.choices do
      let some (target,outcome) := choice.nodeId.bind (retries[·]?) | do
        choices := choices.push choice
        continue
      unless target.nodeId == menu.parentId && choice.outcome.isNone do
        throw (IO.userError s!"misdirected or duplicate retry in {menu.scriptMenuId}")
      -- Earlier panels have one common Master hint rather than individual outcomes.
      unless menu.choices.any (·.outcome.isSome) || outcome.textId == some "routeGuide.retryRooms" do
        choices := choices.push choice
        continue
      choices := choices.push {choice with outcome := some outcome}
      let some serial := choice.serial | throw (IO.userError "retry without option serial")
      let some key := outcome.textId | throw (IO.userError "retry without a template")
      for (lang,values) in templates do
        if let some text := values.find? key then
          locale := locale.push ⟨lang,menu.scriptMenuId,serial,key,text⟩
    bindings := bindings.push {menu with choices}
  return ({table with bindings},locale)

end Clannad
