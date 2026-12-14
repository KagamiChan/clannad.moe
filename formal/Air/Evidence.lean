import Steam.Source
import Air.Carry

namespace Air
open Steam

/-- Compare the three July 19 alternatives with the retained VM at the join. -/
private def julySlice (p : Program) (pick : Carry.Performance) : Bool := Id.run do
  let mut s := State.mk ⟨"seen190", 180382⟩ (fun _ => 0) []
  let mut answers : List Answer := match pick with
    | .accept => [⟨s.pc, 0⟩]
    | .decline i => [⟨s.pc, 1⟩, ⟨⟨"seen190", 183028⟩, i.val⟩]
  let expected := Carry.july19 s.regs pick
  for _ in [:16] do
    if s.pc == ⟨"seen190", 193778⟩ then
      return answers.isEmpty && [18, 19, 20, 6001].all (fun r => s.regs r == expected r)
    let some row := p s.pc | return false
    let mut answer := none
    if let .menu .. := row.op then
      answer := answers.head?
      answers := answers.drop 1
    let some (.next t) := step p s answer | return false
    s := t
  return false

/-- Check both contiguous copy blocks, the unique writer and the branch polarity. -/
def checkEvidence (rows : Array Row) : Bool := Id.run do
  let p := buildProgram rows
  for i in [:69] do
    let save := Loc.mk "seen241" (414302 + i * 14)
    let load := Loc.mk "seen163" (32 + i * 18)
    unless p save == some ⟨save, .copy (12001 + i) (1 + i), save.pc + 14⟩ &&
           p load == some ⟨load, .copy (1 + i) (12001 + i), load.pc + 18⟩ do return false
  unless rows.all (fun r => match r.op with
    | .set 19 _ => r.loc == ⟨"seen190", 192216⟩
    | .copy 19 _ => r.loc == ⟨"seen163", 356⟩
    | .menu 19 _ | .add 19 _ => false
    | _ => true) do return false
  let gate := Loc.mk "seen203" 71548
  let skip := Loc.mk "seen203" 71570
  return p gate == some ⟨gate, .branch 19 .ne 1 ⟨"seen203", 71578⟩, 71570⟩ &&
    p skip == some ⟨skip, .jump ⟨"seen203", 83088⟩, 71578⟩ &&
    p ⟨"seen203", 71578⟩ == some ⟨⟨"seen203", 72298⟩, .menu 6001 2, 72504⟩ &&
    [.accept, .decline 0, .decline 1].all (julySlice p)

end Air
