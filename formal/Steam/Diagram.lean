import Steam.Catalog

/-! Verify a grouped presentation against a decoded guide. Group membership is
unique by construction. A join is a single visual hop and consumes no choice. -/
namespace Steam.Diagram
open Lean

structure Layout where
  rows : Std.HashMap String (String × List String)
  hidden : Std.HashMap String String

private def fields (j : Json) : Except String (List (String × Json)) := do
  return (← j.getObj?).fold (fun a k v => (k,v) :: a) []

private def decode (build : Nat) (j : Json) : Except String Layout := do
  unless (← (← j.getObjVal? "build").getNat?) == build do throw "Wrong diagram build"
  let mut rows : Std.HashMap String (String × List String) := {}
  for (key, group) in ← fields (← j.getObjVal? "groups") do
    let members ← fields group
    unless members.length ≥ 2 && members.any (·.1 == key) do throw s!"Invalid group {key}"
    for (id, edges) in members do
      if rows.contains id then throw s!"Duplicate diagram node {id}"
      let targets : List String ← fromJson? edges
      rows := rows.insert id (key, targets)
  let mut hidden : Std.HashMap String String := {}
  for (key, dst) in ← fields (← j.getObjVal? "hidden") do
    hidden := hidden.insert key (← dst.getStr?)
  return ⟨rows,hidden⟩

def successors : Card → List String
  | .terminal => []
  | .menu _ options _ => options.toList
  | .gate _ yes no => [yes,no]

def owner (d : Layout) (id : String) := d.rows[id]?.map Prod.fst

def edges (d : Layout) (id : String) := (d.rows[id]?.map Prod.snd).getD []

def restore (d : Layout) (id : String) :=
  (edges d id).map fun dst => d.hidden[dst]?.getD dst

/-- A chapter has no source group. Only intra-group edges may enter an interior node. -/
def landing (c : Catalog) (d : Layout) (source : Option String) (dst : String) : Bool :=
  match c.nodes[dst]? with
  | none => false
  | some .terminal => true
  | some _ => (owner d dst).any fun key => key == dst || source == some key

private def faithful (c : Catalog) (d : Layout) (id : String) : Bool :=
  c.nodes[id]?.any fun card =>
    restore d id == successors card &&
      (successors card).all (landing c d (owner d id))

private def layoutValid (c : Catalog) (d : Layout) : Bool := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for (_,card) in c.nodes do
    for dst in successors card do
      counts := counts.insert dst (counts[dst]?.getD 0 + 1)
  let shared := fun dst => counts[dst]?.getD 0 > 1
  for (key,dst) in d.hidden do
    unless key == "join/" ++ dst && !c.nodes.contains key && c.nodes.contains dst && shared dst do
      return false
  for (id,_) in d.rows do
    match c.nodes[id]? with
    | none | some .terminal => return false
    | some card =>
      let targets := (successors card).map fun dst => if shared dst then "join/" ++ dst else dst
      unless edges d id == targets do return false
  return true

def check (c : Catalog) (d : Layout) : Bool :=
  layoutValid c d && c.nodes.keys.all (faithful c d) &&
  c.entries.keys.all fun chapter => c.entries[chapter]?.any (landing c d none)

private theorem allKeys {α} {m : Std.HashMap String α} {p : String → Bool}
    (ok : m.keys.all p = true) {id : String} {v : α} (found : m[id]? = some v) : p id = true := by
  apply List.all_eq_true.mp ok id
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?, found]
  rfl

theorem check_sound {c : Catalog} {d : Layout} (ok : check c d = true) :
    (∀ (id : String) (card : Card), c.nodes[id]? = some card →
      restore d id = successors card ∧
      ∀ dst ∈ successors card, landing c d (owner d id) dst = true) ∧
    (∀ (chapter dst : String), c.entries[chapter]? = some dst → landing c d none dst = true) := by
  simp only [check, Bool.and_eq_true] at ok
  constructor
  · intro id card found
    simpa [faithful, found, List.all_eq_true] using allKeys ok.1.2 found
  · intro chapter dst found
    simpa [found] using allKeys ok.2 found

def verify (catalog : Catalog) (build : Nat) (j : Json) : Except String Unit := do
  let d ← decode build j
  unless check catalog d do throw "Diagram does not restore the catalog"

end Steam.Diagram
