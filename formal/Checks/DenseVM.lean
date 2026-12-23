import Clannad.SearchState
import Clannad.Solver
import Clannad.PackedReplay
import Clannad.Certificate
import Clannad.CardReplay
import Clannad.TrackedHistory

namespace Clannad.Checks.DenseVM
open Clannad Clannad.Solver

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def checkRegMask : IO Unit := do
  let testBits := [0, 1, 62, 63, 64, 65, 127, 128, 191, 192, 255, 256, 319, 320, 382, 383, 384, 385, 450, 512]
  require RegMask.empty.isZero "empty RegMask must be zero"
  require (RegMask.empty.popcount == 0) "empty RegMask popcount must be 0"
  let mut m := RegMask.empty
  for b in testBits do
    m := m.setBit b
  require (!m.isZero) "populated RegMask must not be zero"
  require (m.popcount == testBits.length) s!"expected popcount {testBits.length}, got {m.popcount}"
  for b in testBits do
    require (m.testBit b) s!"bit {b} should be set"
    require (!m.testBit (b + 1000)) s!"bit {b + 1000} should be clear"
  let folded := (m.foldBits [] (fun acc i => i :: acc)).reverse
  require (folded == testBits) s!"foldBits mismatch: {folded} vs {testBits}"
  -- Test clearBit across all words + extra
  let mut cleared := m
  for b in [0, 63, 64, 191, 256, 383, 384, 512] do
    cleared := cleared.clearBit b
    require (!cleared.testBit b) s!"bit {b} should be cleared"
  require (cleared.popcount == testBits.length - 8) "popcount after clearBit mismatch"
  -- Test and / or
  let a := ((RegMask.empty.setBit 3).setBit 130).setBit 400
  let b := ((RegMask.empty.setBit 130).setBit 383).setBit 400
  let both := a.and b
  let either := a.or b
  require ((both.foldBits [] (fun acc i => i :: acc)).reverse == [130, 400]) "RegMask.and mismatch"
  require ((either.foldBits [] (fun acc i => i :: acc)).reverse == [3, 130, 383, 400]) "RegMask.or mismatch"
  require (both == ((RegMask.empty.setBit 400).setBit 130)) "RegMask BEq mismatch"
  require (hash both == hash ((RegMask.empty.setBit 400).setBit 130)) "RegMask Hashable mismatch"

private def checkSlotTableOverflow : IO Unit := do
  -- Build a table with 450 slots (> 384) mixing all banks.
  let mut rawSlots : Array Slot := #[]
  for i in [:150] do
    rawSlots := rawSlots.push ⟨.f, i * 3⟩
    rawSlots := rawSlots.push ⟨.g, i * 2⟩
    rawSlots := rawSlots.push ⟨.a, i⟩
  -- Add duplicates to verify deduplication.
  rawSlots := rawSlots.push ⟨.f, 0⟩
  rawSlots := rawSlots.push ⟨.g, 2⟩
  let table := SlotTable.ofSlots rawSlots.toList
  require (table.slots.size == 450) s!"expected 450 unique slots, got {table.slots.size}"
  -- Verify strict ascending slotCode ordering.
  for i in [:table.slots.size - 1] do
    require (table.codes[i]! < table.codes[i + 1]!) "SlotTable codes must be strictly ascending"
  -- Verify indexOf? completeness & persistentMask.
  for i in [:table.slots.size] do
    let s := table.slots[i]!
    require (table.indexOf? s == some i) s!"indexOf? failed for slot {repr s} at {i}"
    require (table.bitIndex s == i) s!"bitIndex failed for slot {repr s}"
    require (table.bitIndexOfCode (slotCode s) == i) s!"bitIndexOfCode failed for {repr s}"
    require (table.persistentMask.testBit i == (s.bank == .g)) s!"persistentMask wrong for {repr s}"
  -- Verify unindexed slot returns none and non-colliding bitIndex.
  let outside : Slot := ⟨.a, 999⟩
  require (table.indexOf? outside == none) "unindexed slot must return none"
  require (table.bitIndex outside >= table.slots.size) "unindexed slot bitIndex must not collide"

private def checkFlatCodeAndSceneTable : IO Unit := do
  -- Nested unbalanced Code.branch tree mixing .flat and .narration leaves.
  let tree : Code :=
    .branch 5
      (.branch 2 (.narration 2 10 100) (.flat #[⟨12, .set ⟨.f, 1⟩ (.lit 7)⟩, ⟨13, .nar none⟩, ⟨14, .ret⟩]))
      (.branch 4 (.narration 4 20 200) (.flat #[⟨24, .set ⟨.g, 2⟩ (.lit 3)⟩, ⟨25, .returnmenu⟩]))
  let sc1 := Scene.mk 42 #[] tree
  let scDup := Scene.mk 42 #[] (.flat #[⟨99, .ret⟩])
  let scHigh := Scene.mk 12000 #[] (.flat #[⟨1, .set ⟨.a, 5⟩ (.lit 1)⟩, ⟨2, .ret⟩])
  let p : Program := ⟨[sc1, scDup, scHigh], #[⟨1, 42, .lit 1⟩], ⟨.f, 0⟩, #[], #[]⟩
  -- Check findScene? (first wins, dense + overflow high scene ID, missing ID).
  require ((p.findScene? 42).map (·.id) == some 42) "findScene? 42 failed"
  require ((p.fetch ⟨42, 0⟩).map Instr.line == some 10) "first duplicate scene must win"
  require ((p.fetch ⟨12000, 0⟩).map Instr.line == some 1) "high scene ID (>10000) fetch failed"
  require ((p.findScene? 99999).isNone) "missing scene must return none"
  -- Check FlatScene fetch and narrationAt at every pc (and past EOF).
  let flat := FlatScene.ofScene sc1
  for pc in [:15] do
    require (flat.fetch pc == tree.fetch pc) s!"FlatScene.fetch mismatch at pc {pc}"
    require (p.fetch ⟨42, pc⟩ == tree.fetch pc) s!"Program.fetch mismatch at pc {pc}"
    require (flat.narrationAt pc == tree.narrations pc) s!"FlatScene.narrationAt mismatch at pc {pc}"
    require (p.narrationRoom ⟨42, pc⟩ == tree.narrations pc) s!"Program.narrationRoom mismatch at pc {pc}"

private def checkDenseFastStoreAndProjectMask : IO Unit := do
  let slots : List Slot := [⟨.f, 1⟩, ⟨.f, 5⟩, ⟨.g, 0⟩, ⟨.g, 4⟩, ⟨.a, 2⟩]
  let table := SlotTable.ofSlots slots
  let extraSlot : Slot := ⟨.a, 7⟩ -- intentionally outside table
  let seed : Store := [
    (⟨.f, 1⟩, 10),
    (⟨.f, 1⟩, 99), -- shadowed
    (⟨.g, 0⟩, 0),  -- explicit zero shadowing nonzero
    (⟨.g, 0⟩, 5),
    (⟨.g, 4⟩, 3),
    (extraSlot, 12),
    (⟨.a, 2⟩, 0)
  ]
  let mut store := seed
  let mut fast := FastStore.ofStore seed table
  require (fast.eqStore store) "FastStore.ofStore eqStore mismatch on shadowed/zero seed"
  require (fast.regHash == store.regHash) "FastStore.ofStore regHash mismatch"
  -- Apply writes, overwrites-to-zero, and writes to unindexed extraSlot.
  let ops : List (Slot × Int) := [
    (⟨.f, 5⟩, 8),
    (⟨.f, 1⟩, 0),
    (⟨.g, 0⟩, 42),
    (extraSlot, 0),
    (extraSlot, 19),
    (⟨.a, 2⟩, 6)
  ]
  for (r, v) in ops do
    store := store.write r v
    fast := fast.write r v
    require (fast.read r == store.read r) s!"FastStore.read mismatch after write {repr r}={v}"
    require (fast.eqStore store) s!"FastStore.eqStore mismatch after write {repr r}={v}"
    require (fast.regHash == store.regHash) s!"FastStore.regHash mismatch after write {repr r}={v}"
  -- Check projectMask matches list-backed projection (including extraSlot).
  let mask := ((RegMask.empty.setBit (table.bitIndex ⟨.f, 5⟩))
    |>.setBit (table.bitIndex ⟨.g, 0⟩)
    |>.setBit (table.bitIndex ⟨.f, 1⟩)
    |>.setBit (table.bitIndex extraSlot))
  let natMask := Solver.bit ⟨.f, 5⟩ ||| Solver.bit ⟨.g, 0⟩ ||| Solver.bit ⟨.f, 1⟩ ||| Solver.bit extraSlot
  let projDense := fast.projectMask mask
  let projNat := fast.project natMask
  require (projDense == projNat) s!"projectMask mismatch: {projDense} vs {projNat}"
  -- Check changedOnMask
  let fast2 := fast.write ⟨.a, 2⟩ 999
  require (!fast.changedOnMask fast2 mask) "changedOnMask should be false for unmasked slot"
  let fast3 := fast.write ⟨.g, 0⟩ 43
  require (fast.changedOnMask fast3 mask) "changedOnMask should be true for masked slot"

private def checkCsimpReplayShadowedZeroSeeds : IO Unit := do
  -- Small program that reads, writes, branches, narrates, and returns to title.
  let f1 : Slot := ⟨.f, 1⟩
  let g0 : Slot := ⟨.g, 0⟩
  let g2 : Slot := ⟨.g, 2⟩
  let extra : Slot := ⟨.a, 9⟩
  let code : Code :=
    .branch 2 (.narration 2 1 10)
      (.flat #[
        ⟨3, .set f1 (.bin .add (.read f1) (.lit 1))⟩,
        ⟨4, .set g0 (.bin .add (.read g0) (.read f1))⟩,
        ⟨5, .set g2 (.lit 0)⟩,
        ⟨6, .menu f1 #[⟨6, none⟩, ⟨7, none⟩]⟩,
        ⟨8, .returnmenu⟩
      ])
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1, 1, .lit 1⟩], ⟨.f, 99⟩, #[], #[]⟩
  -- Seed with shadowed rows, explicit zero shadowing nonzero, and unindexed slot.
  let seedRegs : Store := [(f1, 4), (f1, 100), (g0, 0), (g0, 77), (g2, 9), (extra, 5), (extra, 0)]
  let start : State := { cursor := some ⟨1, 0⟩, regs := seedRegs }
  let actions : List Action := [.advance, .advance, .advance, .advance, .advance, .choose 1, .advance]
  -- Reference step-by-step transition
  let refFinal := actions.foldlM (transition p) start
  -- replay (uses @[csimp] replayArr at runtime)
  let fastFinal := replay p start actions
  require (fastFinal == refFinal) s!"replay mismatch on shadowed/zero seed: {repr fastFinal} vs {repr refFinal}"
  -- PackedReplay.runArr check
  let arrRun := PackedReplay.runArr p false (fun _ (_ : Unit) n => n)
    (fun s (u : Unit) a => (transitionArr p s a).map (·, u))
    (fun s (_ : Unit) => some s.toState)
    (fun s (_ : Unit) a => (transitionArr p s a).map ArrState.toState)
    start () actions
  require (arrRun == refFinal) "PackedReplay.runArr mismatch on shadowed/zero seed"
  -- PackedReplay.scanMovesArr check
  let moves : List (Action × Nat) := [(.advance, 1), (.choose 1, 1), (.advance, 5)]
  let scanRes := PackedReplay.scanMovesArr p (fun _ (u : Unit) _ => u) (fun (u : Unit) _ => u) start () moves
  require (scanRes.map Prod.fst == refFinal) "PackedReplay.scanMovesArr mismatch on shadowed/zero seed"

def run : IO Unit := do
  checkRegMask
  checkSlotTableOverflow
  checkFlatCodeAndSceneTable
  checkDenseFastStoreAndProjectMask
  checkCsimpReplayShadowedZeroSeeds
  IO.println "Checked dense VM tables, 6-word RegMask, FastStore.projectMask, and csimp replay."

end Clannad.Checks.DenseVM
