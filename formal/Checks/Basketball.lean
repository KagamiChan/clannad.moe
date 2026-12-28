import Clannad.Basketball

namespace Clannad.Verify

/-- Mutate decoded VM instructions, keeping all unrelated branches intact.
Use only the scenes visited by the interval certificate. -/
def basketballTests (p : Program) : IO Unit := do
  let scenes := p.sceneList.filter fun s =>
    [6428,6429,6430,6444,6445,6728,6729,9071,9079].contains s.id
  let withScenes := fun xs => {p with sceneTable := SceneTable.ofList xs}
  unless Basketball.check (withScenes scenes) do
    throw (IO.userError "basketball positive control failed")
  let mutants : List (Nat × Nat × Op) := [
    (6428,256,.set ⟨.f,823⟩ (.lit 1)), -- mark the wrong search area
    (6428,210,.set ⟨.f,829⟩ (.lit 0)),
    (6428,227,.set ⟨.f,27⟩ (.lit 1)), -- practice instead of Mei
    (6428,247,.set ⟨.f,828⟩ (.lit 1)),
    (6429,200,.set ⟨.f,29⟩ (.lit 0)),
    (6729,166,.set ⟨.f,29⟩ (.lit 0)),
    (6430,326,.test (.read ⟨.f,828⟩) 328),
    (6430,328,.test (.read ⟨.f,829⟩) 385), -- bypass both prerequisites
    (6430,383,.set ⟨.f,828⟩ (.lit 1)),
    (6430,1140,.go 1252),
    (6430,603,.go 692), -- skip the losing player ahead of Yoshino
    (6430,1609,.go 1818),
    (6430,1475,.set ⟨.f,836⟩ (.lit 0)),
    (6430,1946,.set ⟨.f,837⟩ (.lit 0)),
    (6444,319,.test (.read ⟨.f,26⟩) 321)]
  for (id,pc,op) in mutants do
    let changed := scenes.map fun s =>
      if s.id != id then s else
      {s with stream := .flat (s.code.modify pc fun i => {i with op})}
    if Basketball.check (withScenes changed) then
      throw (IO.userError s!"accepted basketball mutant at {id}:{pc}")

end Clannad.Verify
