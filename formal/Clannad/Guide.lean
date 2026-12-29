import Lean.Data.Json.FromToJson

namespace Clannad.Guide
open Lean

structure Ref where
  sectionId : String
  nodeId : String
  deriving FromJson, Repr, Inhabited, DecidableEq

inductive ConditionFormula where
  | picked (ref : Ref)
  | observed (ref : Ref)
  | flag (flag : Nat)
  | orbs (minimum : Option Nat) (maximum : Option Nat) (exact : Option Nat)
  | not (expr : ConditionFormula)
  | all (items : Array ConditionFormula)
  | any (items : Array ConditionFormula)
  | atLeast (minimum : Nat) (items : Array ConditionFormula)
  deriving Repr, Inhabited

private partial def parseFormula (j : Json) : Except String ConditionFormula := do
  match ← j.getObjValAs? String "kind" with
  | "picked" => return .picked (← j.getObjValAs? Ref "ref")
  | "observed" => return .observed (← j.getObjValAs? Ref "ref")
  | "flag" => return .flag (← j.getObjValAs? Nat "flag")
  | "orbs" =>
    let minimum : Option Nat ← fromJson? ((j.getObjVal? "minimum").toOption.getD Json.null)
    let maximum : Option Nat ← fromJson? ((j.getObjVal? "maximum").toOption.getD Json.null)
    let exact : Option Nat ← fromJson? ((j.getObjVal? "exact").toOption.getD Json.null)
    let count := (if minimum.isSome then 1 else 0) + (if maximum.isSome then 1 else 0) + (if exact.isSome then 1 else 0)
    unless count == 1 do throw "expected exactly one orb bound in conditionFormula"
    return .orbs minimum maximum exact
  | "not" => return .not (← parseFormula (← j.getObjVal? "expr"))
  | "atLeast" =>
    let minimum ← j.getObjValAs? Nat "minimum"
    let items ← (← j.getObjValAs? (Array Json) "items").mapM parseFormula
    if items.isEmpty || minimum == 0 || minimum > items.size then
      throw s!"invalid atLeast conditionFormula (minimum={minimum}, items={items.size})"
    return .atLeast minimum items
  | k =>
    unless k == "all" || k == "any" do throw s!"unknown conditionFormula kind {k}"
    let items ← (← j.getObjValAs? (Array Json) "items").mapM parseFormula
    if items.isEmpty then throw s!"empty conditionFormula {k}"
    return if k == "all" then .all items else .any items

instance : FromJson ConditionFormula := ⟨parseFormula⟩

inductive JumpKind where
  | transition | retry | menuReturn
  deriving FromJson, Repr, Inhabited, DecidableEq

structure Outcome where
  kind : String
  /-- Locale binding rendered by the guide. It is independent evidence for the
  obligation and must survive edits to the declaration. -/
  textId : Option String := none
  deriving FromJson, Repr, Inhabited

structure Jump where
  kind : JumpKind
  target : Ref
  internal : Option Bool := none
  deriving FromJson, Repr, Inhabited

structure GroupChoice where
  style : String
  choiceRef : Ref
  deriving FromJson, Repr, Inhabited

/-- Canonical `manifest.assets.eventMarks` slot order (8 slots). -/
def eventMarkNames : Array String :=
  #["64HIT", "Spell", "Basketball", "FakeGF", "Master", "Impression", "Baseball", "Graduation"]

/-- Distinguish opening the school route from changing a guest in seen6800. The two ways
to invite Misae and Kouko use distinct school and story flags. -/
inductive GraduationEffect where
  | schoolTransfer | tomoyo | twins | meiAndMisae | misae | koukoSchool | koukoStory
  deriving FromJson, Repr, Inhabited, DecidableEq

structure EventRole where
  event : String
  role : String
  bypass : Option Ref := none
  deriving FromJson, Repr, Inhabited

structure OptionGroup where
  choices : Array GroupChoice
  events : Array Bool
  eventRoles : Option (Array EventRole) := none
  graduationGuest : Option GraduationEffect := none
  participants : Option (Array String) := none
  appearances : Option (Array String) := none
  spellScene : Option String := none
  sistersScene : Option String := none
  deriving FromJson, Repr, Inhabited

structure SelectRef where
  kind : String
  sectionId : Option String := none
  nodeId : Option String := none
  color : Option String := none
  routeId : Option String := none
  effect : Option String := none
  deriving FromJson, Repr, Inhabited

structure Comment where
  summaryId : Option String := none
  selectRefs : Option (Array SelectRef) := none
  events : Option (Array Bool) := none
  optionGroups : Option (Array OptionGroup) := none
  deriving FromJson, Repr, Inhabited

structure Badge where
  side : String
  effect : String
  key : String
  deriving FromJson, Repr, Inhabited

structure RouteDeadline where
  kind : String
  choiceId : String
  followUpId : Option String := none
  route : String
  «when» : Option ConditionFormula := none
  laterMenu : Option Ref := none
  lockoutBranch : Option Ref := none
  deriving FromJson, Repr, Inhabited

structure EndingExclusion where
  choiceId : Option String := none
  excludedTargets : Array Ref
  reachableTargets : Array Ref
  route : Option String := none
  «when» : Option ConditionFormula := none
  deriving FromJson, Repr, Inhabited

structure ScriptGuard where
  conjunct : Option Nat := none
  disjunct : Option Nat := none
  scene : String
  line : Nat
  taken : Bool
  deriving FromJson, Repr, Inhabited, DecidableEq

structure ScriptPoint where
  additionalScope : Option (Array ScriptGuard) := none
  predicate : Option ScriptGuard := none
  stage : Option Nat := none
  conjunct : Option Nat := none
  ifConjuncts : Option (Array Nat) := none
  scope : Option ScriptGuard := none
  scene : String
  line : Nat
  branch : Option Bool := none
  deriving FromJson, Repr, Inhabited

/-- Each reference excludes one physical option independently. The compact
    single-reference form is used by existing chapters. -/
structure ChoiceExclusions where
  refs : Array Ref
  deriving Repr, Inhabited, DecidableEq

instance : FromJson ChoiceExclusions where
  fromJson? j := do
    if let .arr _ := j then
      let refs : Array Ref ← fromJson? j
      if refs.isEmpty then throw "expected at least one excluded option"
      return ⟨refs⟩
    return ⟨#[← fromJson? j]⟩

inductive Visibility where
  | visible | hidden
  deriving FromJson, Repr, Inhabited, DecidableEq

inductive EndingKind where
  | good | «true» | bad | ending
  deriving Repr, Inhabited, DecidableEq

def EndingKind.toString : EndingKind → String
  | .good => "good"
  | .«true» => "true"
  | .bad => "bad"
  | .ending => "ending"

instance : FromJson EndingKind where
  fromJson? j := do
    match ← j.getStr? with
    | "good" => return .good
    | "true" => return .«true»
    | "bad" => return .bad
    | "ending" => return .ending
    | k => throw s!"unknown endingKind {k}"

/-- Why the condition is shown without a separate historical-dependency proof.
These labels record the scope of the guide declaration, not extra VM evidence. -/
inductive ConditionBasis where
  | counter | aggregate | routeState | sourceGuard | retired
  deriving FromJson, Repr, Inhabited, DecidableEq

inductive ConditionMatch where
  | inverted
  | stage (matched : String)
  deriving Repr, Inhabited, DecidableEq

instance : FromJson ConditionMatch where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "inverted" => return .inverted
    | "stage" => return .stage (← j.getObjValAs? String "matched")
    | k => throw s!"unknown conditionMatch kind {k}"

structure RuleKind where
  kind : String
  flag : Option Nat := none
  deriving FromJson, Repr, Inhabited

inductive ProgressRequirement where
  | orbs (minimum : Option Nat) (maximum : Option Nat) (exact : Option Nat)
  | event (key : String)
  deriving Repr, Inhabited, DecidableEq

instance : FromJson ProgressRequirement where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "orbs" =>
      let minimum : Option Nat ← fromJson? ((j.getObjVal? "minimum").toOption.getD Json.null)
      let maximum : Option Nat ← fromJson? ((j.getObjVal? "maximum").toOption.getD Json.null)
      let exact : Option Nat ← fromJson? ((j.getObjVal? "exact").toOption.getD Json.null)
      let count := (if minimum.isSome then 1 else 0) + (if maximum.isSome then 1 else 0) + (if exact.isSome then 1 else 0)
      unless count == 1 do throw "expected exactly one orb bound in progressRequirement"
      return .orbs minimum maximum exact
    | "event" => return .event (← j.getObjValAs? String "key")
    | k => throw s!"unknown progressRequirement kind {k}"

inductive TargetRule where
  | skills (condition : String) (referenceRoomAfter : Ref) (exclude : Option (Array String) := none)
  | choices (groups : Array (Array String)) (clear : Option Nat := none)
      (exactlyOne : Option (String × String) := none)
      (exclude : Option (Array String) := none)
  deriving Repr, Inhabited, DecidableEq

instance : FromJson TargetRule where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "skills" =>
      let condition ← j.getObjValAs? String "condition"
      let exclude : Option (Array String) ← fromJson? ((j.getObjVal? "exclude").toOption.getD Json.null)
      return .skills condition (← j.getObjValAs? Ref "referenceRoomAfter") exclude
    | "choices" =>
      let groups ← j.getObjValAs? (Array (Array String)) "groups"
      if groups.isEmpty || groups.any (·.isEmpty) then
        throw "expected non-empty groups in choices targetRule"
      let clear : Option Nat ← fromJson? ((j.getObjVal? "clear").toOption.getD Json.null)
      let exactlyOneRaw : Option (Array String) ← fromJson? ((j.getObjVal? "exactlyOne").toOption.getD Json.null)
      let exactlyOne : Option (String × String) ← match exactlyOneRaw with
        | none => pure none
        | some arr =>
          if arr.size == 2 then pure (some (arr[0]!, arr[1]!))
          else throw s!"expected exactly 2 entries in targetRule.exactlyOne, got {arr.size}"
      let exclude : Option (Array String) ← fromJson? ((j.getObjVal? "exclude").toOption.getD Json.null)
      return .choices groups clear exactlyOne exclude
    | k => throw s!"unknown targetRule kind {k}"

structure ShrinkingQuiz where
  menus : Array String
  winningChoices : Array String
  wrongChoices : Array String
  goodEnding : String
  badEnding : String
  deriving FromJson, Repr, Inhabited, DecidableEq

/-- Only cross-card intent lives here. Local steps, sibling choices, routes
and the two arms of a transfer already belong to the guide graph. -/
inductive RouteGuidance where
  | sequence (ending : Ref)
  | encounter (help meet alternativeMenu : Ref)
  | conditionalEntry (via : Ref)
  | routeFork (first second : Ref)
  deriving Repr, Inhabited

instance : FromJson RouteGuidance where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "sequence" => return .sequence (← j.getObjValAs? Ref "ending")
    | "encounter" =>
      let refs ← j.getObjValAs? (Array Ref) "requires"
      let [help, meet] := refs.toList | throw "expected two encounter prerequisites"
      return .encounter help meet (← j.getObjValAs? Ref "alternativeMenu")
    | "conditionalEntry" => return .conditionalEntry (← j.getObjValAs? Ref "via")
    | "routeFork" => return .routeFork (← j.getObjValAs? Ref "first") (← j.getObjValAs? Ref "second")
    | k => throw s!"unknown routeGuidance kind {k}"

structure EndingMeta where
  safeTagId : String
  deriving FromJson, Repr, Inhabited

structure Node where
  endingMeta : Option EndingMeta := none
  asideNoteIds : Array String := #[]
  asideRefs : Option (Array SelectRef) := none
  persistentGuard : Option RuleKind := none
  conditionMatch : Option ConditionMatch := none
  visibility : Option Visibility := none
  scriptScopes : Option (Array (Array ScriptGuard)) := none
  unlessChoice : Option ChoiceExclusions := none
  presentation : Option String := none
  scriptPoints : Option (Array ScriptPoint) := none
  /-- Write-only persistent outcomes. They are read by the persistent checker
  and never become ordinary guide observations, so the graph timing is kept. -/
  persistentPoints : Option (Array ScriptPoint) := none
  id : String
  kind : String
  endingKind : Option EndingKind := none
  dateRole : Option String := none
  includesSkipped : Option Bool := none
  skippedOnly : Option Bool := none
  requiresVisit : Option String := none
  repeatObservation : Option String := none
  sideTarget : Option Bool := none
  eventTarget : Option Bool := none
  conditionRef : Option Ref := none
  conditionFormula : Option ConditionFormula := none
  formulaRoutes : Option (Array String) := none
  conditionBasis : Option ConditionBasis := none
  choiceRef : Option Ref := none
  terminal : Option Bool := none
  targetRule : Option TargetRule := none
  returnsToReducedMenu : Option String := none
  searchRooms : Option (Array String) := none
  retryAfter : Option (Array String) := none
  progressRequirement : Option ProgressRequirement := none
  jumps : Array Jump
  routeBadges : Array Badge
  routeDeadlines : Option (Array RouteDeadline) := none
  routeGuidance : Option RouteGuidance := none
  eventMark : Option String := none
  formulaRef : Option Ref := none
  endingExclusions : Option (Array EndingExclusion) := none
  comment : Option Comment := none
  shrinkingQuiz : Option ShrinkingQuiz := none
  deriving FromJson, Repr, Inhabited

/-- Routes classify the outer connective (through negations), not its
truth function. Never inherit scope from a nested branch of a group. -/
private partial def formulaScope (j : Json) : Except String (Option (Array String)) := do
  match ← j.getObjValAs? String "kind" with
  | "not" => formulaScope (← j.getObjVal? "expr")
  | "all" | "any" => fromJson? ((j.getObjVal? "routes").toOption.getD Json.null)
  | _ => return none

attribute [-instance] instFromJsonNode
instance nodeFromJson : FromJson Node where
  fromJson? j := do
    let n ← instFromJsonNode.fromJson? j
    let routes ← if n.conditionFormula.isSome then formulaScope (← j.getObjVal? "conditionFormula")
      else pure none
    return {n with formulaRoutes := routes}

structure SourcePoint where
  asset : Option String := none
  scene : String
  line : Nat
  serial : Option String := none
  deriving FromJson, Repr, Inhabited

structure Edge where
  id : String
  fromId : String
  to : String
  endingWitness : Option SourcePoint := none
  deriving Repr, Inhabited

instance : FromJson Edge where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "from",
      ← j.getObjValAs? String "to",
      ← fromJson? ((j.getObjVal? "endingWitness").toOption.getD Json.null)⟩

structure Subgraph where
  boardId : String
  members : Array String
  entries : Array String
  deriving FromJson, Repr, Inhabited

/-- The persistent clear flag and the existing light card in its first-clear award. -/
structure ClearAward where
  scene : String
  line : Nat
  flag : Nat
  cardId : String
  deriving FromJson, Repr, Inhabited

structure LightOutcome where
  scene : Nat
  armId : String
  cardId : String
  deriving FromJson, Repr, Inhabited

structure Section where
  lightOutcomes : Option (Array LightOutcome) := none
  clearAwards : Option (Array ClearAward) := none
  scope : Option ScriptGuard := none
  sectionId : String
  route : String
  subgraphs : Array Subgraph
  nodes : Array Node
  edges : Array Edge
  deriving FromJson, Repr, Inhabited

structure Choice where
  nodeId : Option String := none
  serial : Option String := none
  index : Nat
  line : Option Nat := none
  extra : Option Bool := none
  outcome : Option Outcome := none
  deriving FromJson, Repr, Inhabited

structure PromptSource where
  trailingSilence : Option String := none
  scene : String
  line : Nat
  serial : String
  deriving FromJson, Repr, Inhabited

structure Variant where
  promptSource : Option PromptSource := none
  id : String
  partnerNodeId : String
  active : Bool
  choices : Array Choice
  deriving FromJson, Repr, Inhabited

structure Round where
  resetLine : Nat
  count : Nat
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SourceLine where
  scene : String
  line : Nat
  deriving FromJson, Repr, Inhabited, DecidableEq

structure AlternatePrompt where
  availability : ConditionFormula
  promptSource : PromptSource
  returnGuard : Option ScriptGuard := none
  returnNextMenuId : Option String := none
  deriving FromJson, Repr, Inhabited

structure AvailabilityGuard where
  source : ScriptGuard
  scope : Option ScriptGuard := none
  deriving Repr, Inhabited

instance : FromJson AvailabilityGuard where
  fromJson? j := do
    let scope ← (j.getObjVal? "scope").toOption.mapM fromJson?
    return ⟨← fromJson? j,scope⟩

structure Menu where
  promptSource : Option PromptSource := none
  additionalScope : Option (Array ScriptGuard) := none
  dateWrites : Option (Array SourceLine) := none
  scope : Option ScriptGuard := none
  round : Option Round := none
  availability : Option ConditionFormula := none
  availabilityGuards : Option (Array AvailabilityGuard) := none
  alternatePrompts : Option (Array AlternatePrompt) := none
  scriptMenuId : String
  parentId : String
  scene : String
  menuLine : Nat
  role : String
  choices : Array Choice
  variants : Option (Array Variant) := none
  deriving FromJson, Repr, Inhabited

structure HiddenMenu where
  sectionId : Option String := none
  parentId : Option String := none
  scriptMenuId : String
  scene : String
  menuLine : Nat
  choices : Array Choice
  deriving FromJson, Repr, Inhabited

structure NodeAvailability where
  restoreCandidate : Option String := none
  availability : ConditionFormula
  guards : Array AvailabilityGuard
  target : Option String := none
  deriving Repr, Inhabited

structure OptionLinks where
  Spell : Ref
  Storage : Ref
  FakeGF : Ref
  Graduation : Ref
  «64HIT» : Ref
  deriving FromJson, Repr, Inhabited

structure Menus where
  optionLinks : Option OptionLinks := none
  bindings : Array Menu := #[]
  hidden : Array HiddenMenu := #[]
  refs : Std.HashMap String (Array String) := {}
  returnMenus : Std.HashMap String String := {}
  nodeAvailability : Std.HashMap String NodeAvailability := {}
  deriving Inhabited

inductive SkipEntranceKind where
  | picked | observed
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SkipEntrance where
  kind : SkipEntranceKind
  ref : Ref
  parentId : String
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SkipBypass where
  parentId : String
  nodeId : String
  skipped : Option String := none
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SkipCause where
  explicitBypasses : Option (Array SkipBypass) := none
  entrances : Array SkipEntrance := #[]
  deriving Repr, Inhabited, DecidableEq

def SkipCause.bypasses (cause : SkipCause) : Array SkipBypass := cause.explicitBypasses.getD #[]

instance : FromJson SkipCause where
  fromJson? j := do
    let k ← j.getObjValAs? String "kind"
    unless k == "not" do throw s!"expected skip cause kind 'not', got {k}"
    -- getObjValAs? treats an absent optional field as null. Require the key first.
    let explicitBypasses : Option (Array SkipBypass) ← fromJson? (← j.getObjVal? "bypasses")
    if explicitBypasses.any (·.isEmpty) then throw "empty skip cause bypasses"
    let expr ← j.getObjVal? "expr"
    let ek ← expr.getObjValAs? String "kind"
    unless ek == "any" do throw s!"expected skip cause expr kind 'any', got {ek}"
    let entrances ← expr.getObjValAs? (Array SkipEntrance) "items"
    if entrances.isEmpty then throw "empty skip cause expr items"
    return { explicitBypasses, entrances }

structure SkipCauses where
  causes : Std.HashMap String SkipCause := {}
  deriving Inhabited

def SkipCauses.entries (sc : SkipCauses) : Array (String × SkipCause) :=
  sc.causes.toArray.qsort fun a b => a.1 < b.1

instance : FromJson SkipCauses where
  fromJson? j := do
    let table ← j.getObjValAs? (RBMap String SkipCause compare) "causes"
    let causes := table.toList.foldl (fun m (k, v) => m.insert k v) ({} : Std.HashMap String SkipCause)
    return { causes }

inductive SteamAchievementKind where
  | prologue
  | allAchievements
  | target
  | orbs
  deriving Repr, Inhabited, DecidableEq

instance : FromJson SteamAchievementKind where
  fromJson? j := do
    match ← fromJson? (α := String) j with
    | "prologue" => return .prologue
    | "all-achievements" => return .allAchievements
    | "target" => return .target
    | "orbs" => return .orbs
    | k => throw s!"unknown steam achievement kind {k}"

structure SteamAchievement where
  id : String
  flag : Nat
  hidden : Bool
  kind : SteamAchievementKind
  nodeId : Option String := none
  targetId : Option String := none
  requiredOrbs : Option Nat := none
  independent : Option Bool := none
  deriving FromJson, Repr, Inhabited, DecidableEq

inductive SaveClearKind where
  | clear
  | orb
  | counter
  | spend
  deriving Repr, Inhabited, DecidableEq

instance : FromJson SaveClearKind where
  fromJson? j := do
    match ← fromJson? (α := String) j with
    | "clear" => return .clear
    | "orb" => return .orb
    | "counter" => return .counter
    | "spend" => return .spend
    | k => throw s!"unknown save clear kind {k}"

structure SaveClear where
  flag : Nat
  kind : SaveClearKind
  endings : Option (Array String) := none
  unlock : Option Bool := none
  guard : Option String := none
  maximum : Option Nat := none
  advanceChoice : Option String := none
  complaint : Option SourceLine := none
  requires : Option Nat := none
  enables : Option (Array Nat) := none
  replay : Option Bool := none
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SaveTarget where
  id : String
  both : Option (Array Nat) := none
  steam : Option Bool := none
  realLive : Option (Array Nat) := none
  addOnly : Option Bool := none
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SaveCounter where
  flag : Nat
  minimum : Nat
  bonus : Nat
  recordChoice : String
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SaveEvent where
  key : String
  target : String
  fact : String
  both : Option (Array Nat) := none
  realLive : Option (Array Nat) := none
  counter : Option SaveCounter := none
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SchoolAnswer where
  flags : Array Nat
  require : Option (Array Nat) := none
  absent : Option (Array Nat) := none
  value : String
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SchoolRecord where
  question : String
  answers : Array SchoolAnswer
  fallback : Option String
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SchoolSave where
  requires : Nat
  overwriteAnswer : Bool
  records : Array SchoolRecord
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SlotScene where
  scene : Nat
  sections : Array String
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SteamState where
  comboCurrent : Nat
  extra : Nat
  ending : Nat
  finalFlag : Nat
  schoolF23 : Nat
  schoolF610 : Nat
  schoolF831 : Nat
  achievementCount : Nat
  mode : Nat
  comboBest : Nat
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SaveBindings where
  steamState : SteamState
  slotScenes : Array SlotScene
  clears : Array SaveClear
  targets : Array SaveTarget
  events : Array SaveEvent
  school : SchoolSave
  deriving FromJson, Repr, Inhabited, DecidableEq

structure SaveData where
  achievements : Array SteamAchievement := #[]
  bindings : SaveBindings := default
  deriving Repr, Inhabited, DecidableEq

end Clannad.Guide
