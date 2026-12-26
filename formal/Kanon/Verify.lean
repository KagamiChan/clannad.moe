import Steam.Reduction
import Steam.Catalog
import Steam.Replay
import Kanon.Evidence

namespace Kanon
open Steam

def entries := (List.range 4).map fun h => ("seen050",h)

def initial (history : Nat) : Clannad.Store :=
  [(slot 12001, history % 2), (slot 12002, history / 2)]

def completion (h : Nat) (id : String) : Reduction.Formula :=
  .fork 0 none (Reduction.flag 12001 (if id == "seen401+340446" then 1 else h % 2))
    (Reduction.flag 12002 (if id == "seen288+385918" then 1 else h / 2))

def scoreEdges (rows : Reduction.Rows) (scores : Array Int) (i : Nat) (gains : Array Int) : Bool :=
  match rows[i]?, scores[i]? with
  | some row, some total =>
    if h : row.children.size = gains.size then
      Required.allLt gains.size fun j valid =>
        scores[row.children[j]'(by rwa [h])]? == some (total + gains[j])
    else false
  | _, _ => false

theorem scoreEdges_sound {rows : Reduction.Rows} {scores gains : Array Int} {i : Nat} {total : Int}
    (b : i < rows.size) (found : scores[i]? = some total) (ok : scoreEdges rows scores i gains = true)
    (j : Fin gains.size) (valid : j.val < rows[i].children.size) :
    scores[rows[i].children[j.val]]? = some (total + gains[j]) := by
  simp [scoreEdges, b, found] at ok
  split at ok
  · exact eq_of_beq (Required.allLt_true ok j.val j.isLt (Nat.zero_le _))
  · contradiction

/-- Intermediate guards can precede the award. Compare only at the next decision or exit. -/
def scorePost (rows : Reduction.Rows) (scores : Array Int) (allowed : Reduction.Post) : Reduction.Post :=
  fun i id =>
    if rows[i]?.any (·.site == id) then
      match scores[i]? with
      | none => .lit false
      | some n => .fork (hash (n,allowed i id)) (some (.bin .eq (.read (slot 6005)) (.lit n)))
          (allowed i id) (.lit false)
    else allowed i id

theorem scorePost_spec {rows : Reduction.Rows} {scores : Array Int} {i : Nat} {total : Int}
    (b : i < rows.size) (found : scores[i]? = some total) (allowed : Reduction.Post) (s : Clannad.Store) :
    (scorePost rows scores allowed i rows[i].site).eval s = true ↔
      (allowed i rows[i].site).eval s = true ∧ s.read (slot 6005) = total := by
  simp [scorePost, b, found, Reduction.Formula.eval, Reduction.Formula.combine, Clannad.Expr.eval, Clannad.truth, and_comm]

def validate (p : Compiled) (allowed : Reduction.Post) (scores : Array Int) (rows : Reduction.Rows) (_ : String) (entry root h : Nat)
    (missing : Std.HashSet String := ∅) :=
  scores[root]? == some 0 &&
    Reduction.check p rows entry root (initial h)
      (Guard.protect missing (scorePost rows scores (Reduction.atExit rows allowed (completion h))))

def verifyPath (model : Compiled) (catalog : Catalog) (entry : String) (history : Nat)
    (answers : List Answer) (target : Loc) : Option Trace := do
  let regs := initial history
  guard (entry == "seen050" && history < 4)
  let gates ← (catalog.walk entry (fun k => regs.read (slot k)) [] answers target).toOption
  let trace ← run model entry regs answers target
  -- Compare before the next decision, including the final stretch to the exit.
  let mut expected := regs.read (slot 6005)
  for a in answers, before in trace.beforeMenus do
    guard (before.read (slot 6005) == expected)
    let .menu _ _ points ← catalog.nodes[s!"{a.menu.scene}+{a.menu.pc}"]? | none
    expected := expected + (← points[a.index]?)
  guard (trace.regs.read (slot 6005) == expected)
  return { trace with gates }

end Kanon
