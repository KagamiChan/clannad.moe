import Clannad.BatchReplay

namespace Clannad
open Lean

private def decodeToken (code : Nat) : BatchAction :=
  let tag := code % 8
  let n := code / 8
  match tag with
  | 0 => .narration n
  | 1 => if n == 1 then .act .advance else .advances n
  | 2 => .act (.choose n)
  | 3 => .act (.answer true)
  | 4 => .act (.answer false)
  | _ => .act .interrupt

/-- Pure kernel-reducible decoder for packed base-65536 witness batch payloads. -/
def decodeBatchNat : Nat → Nat → List BatchAction
  | 0, _ => []
  | k + 1, packed => decodeToken (packed % 65536) :: decodeBatchNat k (packed / 65536)

/-- Compact text-free witness data validates at macro expansion and packs into a single `Nat`. -/
macro "batch! " encoded:str : term => do
  let mut codes : Array Nat := #[]
  for word in encoded.getString.splitOn " " do
    let tag := word.take 1
    let count := (word.drop 1).toNat?
    let code ← match tag, count with
      | "n", some n =>
        if n >= 8192 then Macro.throwError s!"witness count too large: {word}"
        pure (n * 8 + 0)
      | "a", some n =>
        if n >= 8192 then Macro.throwError s!"witness count too large: {word}"
        pure (n * 8 + 1)
      | "c", some i =>
        if i >= 8192 then Macro.throwError s!"witness choice too large: {word}"
        pure (i * 8 + 2)
      | "y", none => pure 3
      | "f", none => pure 4
      | "i", none => pure 5
      | _, _ => Macro.throwError s!"invalid witness instruction {word}"
    codes := codes.push code
  let mut packed : Nat := 0
  for i in [:codes.size] do
    let code := codes[codes.size - 1 - i]!
    packed := packed * 65536 + code
  `(decodeBatchNat $(quote codes.size) $(quote packed))

end Clannad
