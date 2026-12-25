import Clannad.Verify

namespace Clannad.Verify

/-- Only actual route outcomes and awards count, never already-owned bypasses. -/
def routeTargets : String → Array String
  | "misae" => #["misae_0140"]
  | "tomoyo" => #["tomoyo_0950"]
  | "yukine" => #["yukine_0620"]
  | "kyou" => #["fujibayashi_0680"]
  | "ryou" => #["fujibayashi_0490"]
  | "kappei" => #["kappei_0270"]
  | "mei" => #["sunohara_0560", "sunohara_0570"]
  | "kotomi" => #["kotomi_0950"]
  | "fuko" => #["fuuko_1700", "fuuko_1860", "fuuko_1870", "after_story_1830"]
  | "nagisa" => #["nagisa_2010"]
  | "koumura" => #["nagisa_1710"]
  | "akio" => #["after_story_0560", "after_story_0590"]
  | "yoshino" => #["after_story_0970"]
  | "naoyuki" => #["after_story_1760"]
  | "ushio" => #["after_story_1860"]
  | "kouko" => #["after_story_1840"]
  | _ => #[]

structure BadgeClaim where
  id : String
  badge : Guide.Badge
  optionId : String
  sources : Array String

def badgeClaims (ch : Guide.Section) : Array BadgeClaim := Id.run do
  let parents := fun id => (ch.edges.filter (·.to == id)).map (·.fromId)
  let mut claims := #[]
  for n in ch.nodes do
    for b in n.routeBadges do
      unless b.effect == "enter" || b.effect == "exit" do continue
      -- A condition immediately below a single option inherits that intervention.
      let opt := if n.kind == "condition" && (parents n.id).size == 1 then
          (parents n.id)[0]! else n.id
      let sources := if b.effect == "enter" then #[n.id] else
        (ch.edges.filterMap fun e =>
          if e.to != opt && (parents opt).contains e.fromId &&
              ch.nodes.any (fun child => child.id == e.to && child.kind == "option")
          then some e.to else none)
      claims := claims.push (⟨n.id,b,opt,sources⟩ : BadgeClaim)
  return claims

def graduationStart := "after_story_1250"

/-- Canonical guide event-target cards for each `manifest.assets.eventMarks` slot.
These targets represent the event or event-prerequisite milestone to which an
`optionGroups` choice sequence contributes (event contribution / conditional
availability, not standalone full unlock). -/
def eventTargets : String → Array String
  | "64HIT" => #["tomoyo_0520", "tomoyo_0530"]
  | "Spell" => #["apr23_0660", "yukine_0050"]
  | "Basketball" => #["nagisa_1630"]
  | "FakeGF" => #["sunohara_0130", "sunohara_0170", "sunohara_0270", "sunohara_0370", "sunohara_0470"]
  | "Master" => #["fuuko_0850", "fuuko_0150", "apr21_0300", "nagisa_1330", "nagisa_1360"]
  | "Impression" => #["kotomi_0650"]
  | "Baseball" => #["gunfight_0760", "gunfight_0770", "gunfight_0780"]
  -- Reaching Graduation alone does not establish guest attendance.
  | "Graduation" => #[graduationStart]
  | _ => #[]

/-- Observable effects before the next player input. Some choices open a
follow-up menu or event branch instead of changing a persistent flag. -/
inductive EventEffect where
  | increment (flag : Nat)
  | visit (scene line : Nat)

/-- Steam menu coordinates and the event prerequisites controlled by each
branch. A negative polarity preserves eligibility by avoiding a lockout.
Both variants of the twins' scene and the team invitation are meaningful. -/
def eventEffect (targets : Array String) (scene line answer : Nat) :
    Option (EventEffect × Bool) :=
  let forEvents := fun (events : List String) (effect : EventEffect) (want : Bool) =>
    if events.any (fun name => eventTargets name == targets) then some (effect, want) else none
  let tomoyo := ["Spell", "Basketball", "FakeGF", "Baseball"]
  let fuko := ["64HIT", "Spell", "Basketball", "FakeGF", "Master", "Baseball"]
  let earlyFuko := ["Spell", "Basketball", "FakeGF", "Master", "Baseball"]
  let nagisa := ["64HIT", "Spell", "FakeGF"]
  if targets == eventTargets "Impression" then some (.increment 416, true)
  else match scene, line with
  | 415, 1341 => forEvents nagisa (.increment 0) true
  | 415, 1500 => forEvents nagisa (.increment 1) true
  | 415, 1796 => forEvents ("Basketball" :: "Master" :: nagisa) (.increment 2) true
  | 416, 1170 => forEvents ["Spell"] (.increment 3) true
  | 6421, 104 => forEvents ["FakeGF"] (.increment 10) true
  | 5423, 438 => forEvents ["Spell", "FakeGF"] (.visit 5423 494) true
  | 423, 1344 => forEvents [if answer == 0 then "Basketball" else "Baseball"]
      (.increment 17) (answer == 0)
  | 2415, 42 => forEvents tomoyo (.visit 2415 159) true
  | 2415, 159 => forEvents tomoyo (.increment 201) true
  | 416, 318 => forEvents tomoyo (.increment 204) true
  | 417, 925 => forEvents tomoyo (.increment 208) true
  | 2418, 153 => forEvents ["Spell"] (.visit 2418 512) true
  | 2418, 697 => forEvents ["Spell"] (.increment 209) true
  | 2422, 265 => forEvents ["Spell", "Baseball"] (.increment 214) false
  | 2426, 155 => forEvents ["64HIT"] (.increment 220) true
  | 2506, 432 => forEvents ["64HIT"] (.increment 223) true
  | 2511, 742 => forEvents ["64HIT"] (.visit 2511 747) true
  | 417, 1821 => forEvents earlyFuko (.visit 417 1835) true
  | 417, 1835 => forEvents earlyFuko (.visit 1417 75) true
  | 417, 1899 => forEvents ["64HIT", "Spell", "FakeGF", "Baseball"] (.visit 417 1923) true
  | 417, 1923 => forEvents ["64HIT", "Spell", "FakeGF", "Baseball"] (.visit 1417 75) true
  | 1417, 75 => forEvents fuko (.increment 130) true
  | 418, 389 | 418, 406 => forEvents fuko (.visit 1418 288) true
  | 1418, 288 => forEvents fuko (.increment 128) true
  | 423, 756 | 6423, 1073 => forEvents ["Master"] (.increment 819) true
  | 6424, 651 => forEvents ["Master"] (.increment 136) false
  | 415, 2196 => forEvents ["Spell", "Basketball"] (.increment 630) true
  | 417, 1996 => forEvents ["64HIT", "Spell"] (.increment 631) true
  | 418, 636 => forEvents ["Spell"] (.increment 632) true
  | 418, 456 => forEvents ["64HIT"] (.increment 500) true
  | 5418, 527 => forEvents ["Master"] (.increment 502) true
  | 419, 340 => forEvents ["64HIT"] (.visit 419 365) true
  | 419, 369 => forEvents ["64HIT"] (.visit 419 386) true
  | 420, 115 => forEvents ["Basketball", "Baseball"] (.visit 7100 56) true
  | 7100, 56 => forEvents ["Basketball", "Baseball"] (.visit 7100 270) true
  | 7100, 270 => forEvents ["Basketball", "Baseball"] (.increment 812) true
  | 3415, 135 => forEvents ["Basketball"] (.increment 300) false
  | 3423, 290 => forEvents ["Spell", "FakeGF"] (.increment 306) (answer == 1)
  | 6426, 1191 => forEvents ["Basketball"] (.visit 6426 1216) true
  | 6426, 1216 => forEvents ["Basketball"] (.increment 830) (answer == 0)
  | 6426, 1929 => forEvents ["Basketball"] (.visit 6426 1935) true
  | 6428, 578 => forEvents ["Basketball"] (.increment 27) true
  | _, _ => none

/-- Structural validity of `choice.style` within an `OptionGroup`:
every entry is `"+"` (continues to a later choice) or `"-"` (terminal/contributing
step), the last choice is always `"-"`, and multi-choice sequences begin with `"+"`. -/
def validGroupStyles (choices : Array Guide.GroupChoice) : Bool :=
  !choices.isEmpty &&
  choices.all (fun c => c.style == "+" || c.style == "-") &&
  choices.back!.style == "-" &&
  (choices.size == 1 || choices[0]!.style == "+")

/-- An `OptionGroup` must carry an 8-slot `events` bit-vector with at least one active flag. -/
def validGroupEvents (events : Array Bool) : Bool :=
  events.size == Guide.eventMarkNames.size && events.any id

structure OptionGroupClaim where
  nodeId : String
  groupIndex : Nat
  group : Guide.OptionGroup

def optionGroupClaims (ch : Guide.Section) : Array OptionGroupClaim := Id.run do
  let mut claims := #[]
  for n in ch.nodes do
    for (gi, g) in (n.comment.bind (·.optionGroups) |>.getD #[]).toList.enum do
      claims := claims.push ⟨n.id, gi, g⟩
  return claims

/-- The branch that must account for attendance in seen6800. The two ways
to invite Misae and Kouko use distinct school and story flags. -/
inductive Attendance where
  | tomoyo | twins | meiAndMisae | misae | koukoSchool | koukoStory
  deriving BEq, DecidableEq, Repr

def Attendance.ofString? : String → Option Attendance
  | "tomoyo" => some .tomoyo
  | "twins" => some .twins
  | "meiAndMisae" => some .meiAndMisae
  | "misae" => some .misae
  | "koukoSchool" => some .koukoSchool
  | "koukoStory" => some .koukoStory
  | _ => none

/-- Derive Graduation guest attendance directly from structured `eventClaims`. -/
def graduationAttendance (group : Guide.OptionGroup) : Option Attendance :=
  (group.eventClaims.getD #[]).findSome? fun
    | .participates "Graduation" _ (some att) _ => Attendance.ofString? att
    | _ => none

def Attendance.card : Attendance → String
  | .tomoyo => "after_story_1320"
  | .twins => "after_story_1360"
  | .meiAndMisae | .misae => "after_story_1500"
  | .koukoSchool | .koukoStory => "after_story_1570"

/-- Positive arms of seen6800:18024, 18030, 18039 and 18288.
For alternative invitations, isolate the claimed source from the bypass. -/
def Attendance.flags : Attendance → List (Nat × Int)
  | .tomoyo => [(31,1),(826,1)]
  | .twins => [(14,1)]
  | .meiAndMisae => [(17,1),(18,0),(21,1),(833,0)]
  | .misae => [(21,0),(833,1)]
  | .koukoSchool => [(29,1),(615,0)]
  | .koukoStory => [(29,0),(615,1)]

/-- Character-specific VM effect for a `participates` claim at a menu coordinate.
Prevents attributing a choice's flag/scene effect to the wrong character. -/
def characterEventEffect (evName char : String) (scene line answer : Nat) :
    Option (EventEffect × Bool) :=
  let ok (chars : List String) :=
    if chars.contains char then eventEffect (eventTargets evName) scene line answer else none
  match scene, line with
  | 415, 1341 | 415, 1500 =>
    if evName == "Spell" then ok ["nagisa", "akio"] else ok ["nagisa"]
  | 415, 1796 =>
    if evName == "Spell" then ok ["nagisa", "akio"] else ok ["nagisa"]
  | 416, 1170 | 6421, 104 | 5423, 438 => ok ["nagisa"]
  | 423, 1344 => if answer == 0 then ok ["akio"] else none
  | 2415, 42 | 2415, 159 | 416, 318 | 417, 925 | 2418, 153 | 2418, 697 | 2422, 265 => ok ["tomoyo"]
  | 2426, 155 => ok ["koumura"]
  | 2506, 432 => ok ["kyou"]
  | 2511, 742 => ok ["tomoyo"]
  | 417, 1821 | 417, 1835 | 417, 1899 | 417, 1923 | 1417, 75
  | 418, 389 | 418, 406 | 1418, 288 | 423, 756 | 6423, 1073 | 6424, 651 | 5418, 527 => ok ["fuko"]
  | 415, 2196 | 417, 1996 | 418, 636 => ok ["misae"]
  | 418, 456 | 419, 340 | 419, 369 => ok ["yukine"]
  | 420, 115 | 7100, 56 | 7100, 270 => ok ["yoshino"]
  | 3415, 135 => ok ["ryou"]
  | 3423, 290 =>
    if evName == "Spell" then ok ["kyou"]
    else if evName == "FakeGF" && answer == 0 then ok ["ryou"]
    else none
  | 6426, 1191 => ok ["koumura"]
  | 6426, 1216 =>
    if answer == 0 then ok ["koumura", "yoshino"] else ok ["akio", "nagisa"]
  | 6426, 1929 => ok ["akio"]
  | 6428, 578 => ok ["nagisa"]
  | _, _ => none

/-- Target milestones for `necessity` claims. For `Master`, choices after Apr 21
guard the later Master milestones rather than `apr21_0300`. For `FakeGF` rejoin
after `apr21_0060`, the target is Nagisa's FakeGF scene `sunohara_0270`. -/
def necessityTargets (evName : String) (prereqRef : Option Guide.Ref) (nodeId : String)
    (group : Guide.OptionGroup) : Array String :=
  if evName == "Graduation" then
    match graduationAttendance group with
    | some guest => #[guest.card]
    | none => eventTargets "Graduation"
  else if evName == "FakeGF" && prereqRef.isSome then
    #["sunohara_0270"]
  else if evName == "Master" && nodeId == "apr18_0290" then
    #["apr21_0300", "fuuko_0850"]
  else if evName == "Master" then
    #["fuuko_0850"]
  else
    eventTargets evName

/-- Excluded candidate scene cards for an `excludes` claim. -/
def excludedTargets (evName char : String) : Array String :=
  match evName, char with
  | "FakeGF", "ryou" => #["sunohara_0170"]
  | "FakeGF", "kyou" => #["sunohara_0130"]
  | "FakeGF", "nagisa" => #["sunohara_0270"]
  | "FakeGF", "tomoyo" => #["sunohara_0370"]
  | "FakeGF", "fuko" => #["sunohara_0470"]
  | _, _ => #[]

/-- Priority decision point, higher-priority target, lower-priority target, and
scene/line coordinates of the two VM branch tests that must both hold simultaneously. -/
structure PrioritySpec where
  startCard : String
  higherTargets : Array String
  lowerTargets : Array String
  conds : List (Nat × Nat)

def prioritySpec (evName higher lower : String) : Option PrioritySpec :=
  match evName, higher, lower with
  | "Spell", "tomoyo", "nagisa" =>
    some ⟨"apr23_0660", #["apr23_0770"], #["apr23_0820"], [(5423, 596), (5423, 652)]⟩
  | "Spell", "nagisa", "tomoyo" =>
    some ⟨"apr23_0660", #["apr23_0820"], #["apr23_0770"], [(5423, 596), (5423, 652)]⟩
  | "Basketball", "yoshino", "akio"
  | "Basketball", "yoshino", "nagisa" =>
    some ⟨"nagisa_1450", #["nagisa_1460"], #["nagisa_1580", "nagisa_1590"], [(6430, 959)]⟩
  | "Basketball", "akio", "yoshino"
  | "Basketball", "nagisa", "yoshino" =>
    some ⟨"nagisa_1450", #["nagisa_1580", "nagisa_1590"], #["nagisa_1460"], [(6430, 959)]⟩
  | _, _, _ => none

end Clannad.Verify
