import Clannad.BatchReplay
import Lean

namespace Clannad
open Lean

/-- Compact text-free witness data elaborates to a flat list of batch instructions. -/
macro "batch! " encoded:str : term => do
  let mut elems := #[]
  for word in encoded.getString.splitOn " " do
    let tag := word.take 1
    let count := (word.drop 1).toNat?
    let term ← match tag,count with
      | "n",some n => `(BatchAction.narration $(quote n))
      | "a",some 1 => `(BatchAction.act Action.advance)
      | "a",some n => `(BatchAction.advances $(quote n))
      | "c",some i => `(BatchAction.act (Action.choose $(quote i)))
      | "y",none => `(BatchAction.act (Action.answer true))
      | "f",none => `(BatchAction.act (Action.answer false))
      | "i",none => `(BatchAction.act Action.interrupt)
      | _,_ => Macro.throwError s!"invalid witness instruction {word}"
    elems := elems.push term
  `([$elems,*])

end Clannad
