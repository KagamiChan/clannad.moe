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

/-- Canonical `manifest.assets.eventMarks` slot order (8 slots). -/
def eventMarkNames : Array String :=
  #["64HIT", "Spell", "Basketball", "FakeGF", "Master", "Impression", "Baseball", "Graduation"]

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
  | "Impression" => #["kotomi_0650", "kotomi_0950"]
  | "Baseball" => #["gunfight_0760", "gunfight_0770", "gunfight_0780"]
  | "Graduation" => #["nagisa_2010", "after_story_1250"]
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
  events.size == eventMarkNames.size && events.any id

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

end Clannad.Verify
