import Steam.CatalogReduction
import Kanon.Verify

namespace Kanon
open Steam Lean

def verifyCatalog (c : Catalog) (bundle : Json) (scores : Array Int) : Except String Unit := do
  let (rows,roots) ← c.reductionInputs bundle entries [12001,12002]
  unless scores.size == rows.size do throw "Missing Kanon scores"
  for h : i in [:rows.size] do
    let row := rows[i]
    if let some (.menu _ _ gains) := c.nodes[row.site]? then
      unless scoreEdges rows scores i gains do throw s!"Score mismatch at {row.site}"
  for (scene,h) in entries do
    let root ← (← roots.getObjVal? s!"{scene}/{h}").getNat?
    let regs := initial h
    unless c.checkReduction rows scene root (c.initial fun k => regs.read (slot k)) do
      throw s!"Catalog reduction failed at {scene}/{h}"

end Kanon
