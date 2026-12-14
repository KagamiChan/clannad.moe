import Steam.Source
import Clannad.Semantics

/-! Check a published chapter against the same ordered answers and exit as VM replay.
Guide predicates read a separate CLANNAD store. Menu slots encode a skipped menu
as zero and a selected option as its one-based index. -/

namespace Steam
open Lean

inductive Card where
  | terminal
  | menu (slot : Clannad.Slot) (options : Array String) (points : Array Int)
  | gate (test : Clannad.Expr) (yes no : String)

structure Catalog where
  entries : Std.HashMap String String
  nodes : Std.HashMap String Card
  private clears : List Nat

namespace Catalog

private def key (loc : Loc) := s!"{loc.scene}+{loc.pc}"
def score : Clannad.Slot := ⟨.f, 0⟩

private def fields (j : Json) : Except String (List (String × Json)) := do
  return (← j.getObj?).fold (fun a k v => (k,v) :: a) []

private abbrev Menus := Std.HashMap String (Clannad.Slot × Nat)

private partial def predicate (menus : Menus) (j : Json) :
    StateT (List Nat) (Except String) Clannad.Expr := do
  let parts ← j.getArr?
  match parts with
  | #[.str "picked", .str id, i] | #[.str "carried", .str id, i] =>
    let some (slot, count) := menus[id]? | throw s!"Unknown menu {id}"
    let index ← i.getNat?
    unless index < count do throw s!"Invalid option at {id}"
    return .bin .eq (.read slot) (.lit (index + 1))
  | #[.str "visited", .str id] =>
    let some (slot, _) := menus[id]? | throw s!"Unknown menu {id}"
    return .bin .ne (.read slot) (.lit 0)
  | #[.str "score", threshold] => return .bin .ge (.read score) (.lit (← threshold.getInt?))
  | #[.str "clear", k] =>
    let n ← k.getNat?
    modify (n :: ·)
    return .bin .ne (.read ⟨.g, n⟩) (.lit 0)
  | #[.str "not", t] => return .bin .eq (← predicate menus t) (.lit 0)
  | _ =>
    let some (Json.str op) := parts[0]? | throw "Invalid gate"
    unless (op == "and" || op == "or") && parts.size ≥ 3 do throw s!"Invalid gate {op}"
    let mut expr ← predicate menus parts[1]!
    for t in parts[2:] do
      expr := .bin (if op == "and" then .and else .or) expr (← predicate menus t)
    return expr

private def visit (nodes : Std.HashMap String Card) (active seen : Std.HashSet String)
    (id : String) : Nat → Except String (Std.HashSet String)
  | 0 => throw s!"Cycle at {id}"
  | fuel + 1 => do
    if active.contains id then throw s!"Cycle at {id}"
    if seen.contains id then return seen
    let some card := nodes[id]? | throw s!"Missing card {id}"
    let children := match card with
      | .gate _ yes no => #[yes, no]
      | .menu _ opts _ => opts
      | .terminal => #[]
    children.foldlM (fun acc dst => visit nodes (active.insert id) acc dst fuel) (seen.insert id)

def chapterSites (c : Catalog) (name : String) : Except String (Std.HashSet String) := do
  let some root := c.entries[name]? | throw s!"Missing chapter {name}"
  visit c.nodes {} {} root (c.nodes.size + 1)

def decode (j : Json) (build : Nat) : Except String Catalog := do
  unless (← (← j.getObjVal? "build").getNat?) == build do throw "Wrong catalog build"
  let mut entries : Std.HashMap String String := {}
  for (entry, root) in ← fields (← j.getObjVal? "entries") do
    entries := entries.insert entry (← root.getStr?)
  let rows ← fields (← j.getObjVal? "nodes")
  let mut menus : Menus := {}
  for (id, node) in rows do
    if let .ok opts := node.getObjVal? "options" then
      menus := menus.insert id (⟨.a, menus.size⟩, (← opts.getArr?).size)
  let mut nodes : Std.HashMap String Card := {}
  let mut clears := []
  for (id, node) in rows do
    match menus[id]?, node.getObjVal? "test", node.getObjVal? "marker" with
    | some (slot, count), .error _, .error _ =>
      let opts ← (← (← node.getObjVal? "options").getArr?).mapM Json.getStr?
      let points ← match node.getObjVal? "score" with
        | .ok a => (← a.getArr?).mapM Json.getInt?
        | .error _ => pure (Array.mkArray count 0)
      unless count > 0 && count == points.size do throw s!"Invalid options at {id}"
      nodes := nodes.insert id (.menu slot opts points)
    | none, .ok t, .error _ =>
      let (expr, keys) ← (predicate menus t).run clears
      clears := keys
      nodes := nodes.insert id (.gate expr (← (← node.getObjVal? "yes").getStr?)
        (← (← node.getObjVal? "no").getStr?))
    | none, .error _, .ok _ => nodes := nodes.insert id .terminal
    | _, _, _ => throw s!"Invalid card {id}"
  let mut seen := {}
  for (_, root) in entries do
    seen ← visit nodes {} seen root (nodes.size + 1)
  unless !entries.isEmpty && seen.size == nodes.size do throw "Disconnected catalog"
  return ⟨entries, nodes, clears⟩

def initial (catalog : Catalog) (regs : Nat → Int) : Clannad.Store :=
  catalog.clears.map fun n => (⟨.g, n⟩, regs n)

def validClears (c : Catalog) (allowed : List Nat) : Bool :=
  c.clears.all allowed.contains

def addPoints (s : Clannad.Store) (points : Int) : Clannad.Store :=
  if points = 0 then s else s.write score (s.read score + points)

def select (s : Clannad.Store) (slot : Clannad.Slot) (j : Nat) (points : Int) :=
  addPoints (s.write slot (j + 1)) points

private def pick (catalog : Catalog) (s : Clannad.Store) (a : Answer) :
    Except String (Clannad.Store × String) := do
  let id := key a.menu
  let some (.menu slot opts points) := catalog.nodes[id]? | throw s!"Unknown menu {id}"
  let some dst := opts[a.index]? | throw s!"Invalid option at {id}"
  return (select s slot a.index points[a.index]!, dst)

def walk (catalog : Catalog) (entry : String) (regs : Nat → Int)
    (prior answers : List Answer) (target : Loc) : Except String (List (String × Bool)) := do
  let some root := catalog.entries[entry]? | throw s!"Unknown chapter {entry}"
  let mut s := catalog.initial regs
  for a in prior do s := (← pick catalog s a).1
  let mut remaining := answers
  let mut arms := []
  let mut id := root
  for _ in [:catalog.nodes.size] do
    match catalog.nodes[id]? with
    | none => throw s!"Missing card {id}"
    | some (.gate t yes no) =>
      let arm := t.eval s != 0
      arms := (id,arm) :: arms
      id := if arm then yes else no
    | some (.menu ..) =>
      let a :: rest := remaining | throw s!"Missing answer at {id}"
      unless key a.menu == id do throw s!"Expected {id}, received {key a.menu}"
      let (updated, dst) ← pick catalog s a
      s := updated
      id := dst
      remaining := rest
    | some .terminal =>
      unless remaining.isEmpty && id == key target do throw s!"Wrong terminal at {id}"
      return arms.reverse
  throw s!"Cycle at {id}"

def check (catalog : Catalog) (entry : String) (regs : Nat → Int)
    (prior answers : List Answer) (target : Loc) : Except String Unit :=
  (catalog.walk entry regs prior answers target).map (fun _ => ())

end Catalog
end Steam
