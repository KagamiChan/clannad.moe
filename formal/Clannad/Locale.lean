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
  ⟨"Gains a level or reaches Master if below Master; returns to this menu at Master",
    "Master 未満ならレベルアップまたは Master 達成、Master ならこのメニューに戻る",
    "未达 Master 时提升一级或达成 Master；已达 Master 时返回本菜单","conditional-retry"⟩,
  ⟨"Gains a level until done twice; returns to this menu afterward",
    "2回成功するまでレベルアップ、その後はこのメニューに戻る",
    "成功两次前提升一级，之后再选会返回本菜单","conditional-retry"⟩,
  ⟨"Fails; returns to this menu",
    "失敗。このメニューに戻る",
    "失败，返回本菜单","retry"⟩,
  ⟨"Returns to this menu after the scene (not completed)",
    "場面の後このメニューに戻る（未達成）",
    "看完这一幕后返回本菜单（未完成）","retry"⟩,
  ⟨"Leaves the menu (quit)","いたずらをやめる","离开菜单（略去）","exit"⟩,
  ⟨"Advance / level up","進行／レベルアップ","前进/升级","advance"⟩,
  ⟨"Special prank (bread)","特殊な悪戯（パン）","特殊恶作剧（面包）","advance"⟩,
  ⟨"If you have searched both the empty classrooms and the reference room, you return to this menu",
    "空き教室と資料室を両方調べてあると、このメニューに戻る",
    "空教室和资料室都找过时，返回本菜单重新选区域","conditional-retry"⟩]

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
    | "17001020", "conditional-retry" => some 0
    | "17001030", "conditional-retry" => some 1
    | "17001030", "retry" => some 3
    | "17001030", "advance" => some 5
    | "17001040", "retry" => some 2
    | "17001050", "retry" => some 2
    | "17001050", "conditional-retry" => some 0
    | "04013310", "exit" => some 4
    | "04015080", "exit" => some 4
    | "04016300", "advance" => some 6
    | "18071070", "conditional-retry" => some 7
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

/-- Project option retries onto the same physical choices used for VM replay.
Only a jump back to the owning menu can supply its outcome. -/
def loadMenuOutcomes (root : System.FilePath) (book : Array Guide.Section)
    (table : Guide.Menus) : IO (Guide.Menus × Array LocaleOutcome) := do
  let mut locale ← loadLocaleOutcomes root
  let languages ← loadLocaleLanguages root
  let mut retries : Std.HashMap String (Guide.Ref × Guide.Outcome) := {}
  for chapter in book do
    for node in chapter.nodes do
      for jump in node.jumps do
        let some outcome := jump.retry | continue
        unless jump.kind == .retry && jump.target.sectionId == chapter.sectionId &&
            (outcome.kind == "retry" || outcome.kind == "conditional-retry") &&
            !retries.contains node.id do
          throw (IO.userError s!"invalid retry declaration on {node.id}")
        retries := retries.insert node.id (jump.target,outcome)
  let mut cache : Std.HashMap (String × String) (RBMap String String compare) := {}
  let mut bindings := #[]
  for menu in table.bindings do
    let mut choices := #[]
    for choice in menu.choices do
      let some (target,outcome) := choice.nodeId.bind (retries[·]?) | do
        choices := choices.push choice
        continue
      unless target.nodeId == menu.parentId && choice.outcome.isNone do
        throw (IO.userError s!"misdirected or duplicate retry in {menu.scriptMenuId}")
      choices := choices.push {choice with outcome := some outcome}
      let some serial := choice.serial | throw (IO.userError "retry without option serial")
      let some key := outcome.textId | continue
      for lang in languages do
        let file := (lang,target.sectionId)
        if !cache.contains file then
          let path := root / lang / "sections" / (target.sectionId ++ ".json")
          let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
          cache := cache.insert file (← IO.ofExcept (doc.getObjValAs? _ "values"))
        if let some text := cache[file]!.find? key then
          locale := locale.push ⟨lang,menu.scriptMenuId,serial,key,text⟩
    bindings := bindings.push {menu with choices}
  return ({table with bindings},locale)

end Clannad
