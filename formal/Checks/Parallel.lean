namespace Clannad.Verify

/-- Distribute scheduled indices round-robin and join every worker before
reporting errors, so callers can safely release shared resources. -/
def runIndexed {α : Type} (size : Nat) (schedule : Array Nat) (limit : Nat)
    (run : Nat → IO α) : IO (Array α) := do
  let count := min limit schedule.size
  let workers ← (Array.range count).mapM fun offset =>
    IO.asTask (prio := .dedicated) do
      let mut batch := #[]
      let mut pos := offset
      while pos < schedule.size do
        let i := schedule[pos]!
        pos := pos + count
        unless i < size do throw (IO.userError s!"invalid worker index {i}")
        batch := batch.push (i, ← (run i).toBaseIO)
      return batch
  let batches ← workers.mapM fun worker => IO.wait worker
  let mut slots := Array.mkArray size none
  for batch in batches do
    for (i, result) in ← IO.ofExcept batch do
      if slots[i]!.isSome then throw (IO.userError s!"duplicate worker result {i}")
      slots := slots.set! i (some result)
  let mut ordered := Array.mkEmpty size
  for i in [:size] do
    let some result := slots[i]! | throw (IO.userError s!"missing worker result {i}")
    ordered := ordered.push result
  ordered.mapM IO.ofExcept

def indexedWorkerTests : IO Unit := do
  let run := fun schedule => runIndexed 3 schedule 2 (fun i => pure i)
  unless (← run #[2,0,1]) == #[0,1,2] do
    throw (IO.userError "worker results out of order")
  for schedule in #[#[0,2], #[0,1,2,1]] do
    if let .ok _ ← (run schedule).toBaseIO then
      throw (IO.userError s!"accepted invalid worker schedule {schedule}")

end Clannad.Verify
