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
  | 415, 1796 => forEvents ("Graduation" :: "Basketball" :: "Master" :: nagisa) (.increment 2) true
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

/-- Canonical satisfaction/completion cards for necessity (`required` / `requiredIfVisited`)
and bypass (`alternative`) verification. For `"64HIT"`, `tomoyo_0520` is only the combo-scene
entry; `Badges.necessitySites` checks its `persistentPoints` (`seen2511.ss:1081`, `64 <= F[1123]`)
so runs with fewer than 64 hits never count as completing the 64-hit outcome. -/
def necessityTargets : String → Array String
  | "64HIT" => #["tomoyo_0520"]
  | "Master" => #["fuuko_0850"]
  | "Baseball" => #["gunfight_0760", "gunfight_0770", "gunfight_0780"]
  | _ => #[]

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

/-- Structural validity of `graduationGuest` and `eventRoles` on an `OptionGroup`. -/
def validGroupRoles (group : Guide.OptionGroup) : Bool := Id.run do
  let hasGrad := group.events[7]?.getD false
  if group.graduationGuest.isSome && !hasGrad then return false
  if hasGrad && group.eventRoles.isSome && group.graduationGuest.isNone then return false
  let some roles := group.eventRoles | return true
  let mut seen : Array String := #[]
  for entry in roles do
    let some idx := Guide.eventMarkNames.findIdx? (· == entry.event) | return false
    unless group.events[idx]?.getD false do return false
    if seen.contains entry.event then return false
    seen := seen.push entry.event
    if (entry.role == Guide.OptionGroupRoleKind.alternative) != entry.bypass.isSome then return false
  return true

structure OptionGroupClaim where
  nodeId : String
  groupIndex : Nat
  group : Guide.OptionGroup

def OptionGroupClaim.roleFor (claim : OptionGroupClaim) (evName : String) :
    Option Guide.OptionGroupEventRole :=
  claim.group.eventRoles.bind fun roles => roles.find? (·.event == evName)

def optionGroupClaims (ch : Guide.Section) : Array OptionGroupClaim := Id.run do
  let mut claims := #[]
  for n in ch.nodes do
    for (gi, g) in (n.comment.bind (·.optionGroups) |>.getD #[]).toList.enum do
      claims := claims.push ⟨n.id, gi, g⟩
  return claims

def graduationCard : Guide.GraduationGuest → String
  | .tomoyo => "after_story_1320"
  | .twins => "after_story_1360"
  | .meiAndMisae | .misae => "after_story_1500"
  | .koukoSchool | .koukoStory => "after_story_1570"

/-- Positive arms of seen6800:18024, 18030, 18039 and 18288.
For alternative invitations, isolate the claimed source from the bypass. -/
def graduationFlags : Guide.GraduationGuest → List (Nat × Int)
  | .tomoyo => [(31,1),(826,1)]
  | .twins => [(14,1)]
  | .meiAndMisae => [(17,1),(18,0),(21,1),(833,0)]
  | .misae => [(21,0),(833,1)]
  | .koukoSchool => [(29,1),(615,0)]
  | .koukoStory => [(29,0),(615,1)]

end Clannad.Verify
