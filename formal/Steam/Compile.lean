import Steam.Source
import Clannad.Syntax

namespace Steam

/-- Scene-local indexes are internal. Instruction lines retain the original byte offsets. -/
structure Compiled where
  program : Clannad.Program
  scenes : Array String

def slot (k : Nat) : Clannad.Slot := ⟨.f, k⟩

private def lower (limit : Nat) (resolve : Loc → Option Clannad.Cursor) (r : Row) : Option Clannad.Op := do
  match r.op with
  | .jump t => return .go (← resolve t).pc
  | .transfer scene => return .jump (← resolve ⟨scene, 0⟩).scene 0
  | .call t =>
    let dst ← resolve t
    return .call dst.scene dst.pc
  | .ret => return .ret
  | .branch k cmp value t =>
    let op := match cmp with
      | .eq => Clannad.Bin.eq
      | .ne => .ne
      | .le => .le
    return .test (.bin op (.read (slot k)) (.lit value)) (← resolve t).pc
  | .menu k n => return .menu (slot k) (mkArray n ⟨r.loc.pc, none⟩)
  | .set k v => return .set (slot k) (.lit v)
  | .add k v => return .set (slot k) (.bin .add (.read (slot k)) (.lit v))
  | .copy dst src => return .set (slot dst) (.read (slot src))
  | .exit => return .returnmenu
  -- Unresolved stops cannot reach another instruction or a successful exit.
  | .stop => return .go limit

def compile (rows : Array Row) : Option Compiled := do
  let names := (rows.map (·.loc.scene)).toList.eraseDups.toArray
  let groups := names.map fun name => rows.filter (·.loc.scene == name)
  let resolve := fun (t : Loc) => do
    let scene ← names.findIdx? (· == t.scene)
    let pc ← (← groups[scene]?).findIdx? (·.loc.pc ≥ t.pc)
    return Clannad.Cursor.mk scene pc
  let mut scenes := #[]
  for group in groups do
    let mut code := #[]
    let mut after := 0
    for r in group do
      guard (after ≤ r.loc.pc)
      after := r.after
      code := code.push (Clannad.Instr.mk r.loc.pc (← lower group.size resolve r))
    scenes := scenes.push (Clannad.Scene.mk scenes.size #[] (.flat code))
  return ⟨⟨scenes.toList, #[], slot 0, #[], #[]⟩, names⟩

end Steam
