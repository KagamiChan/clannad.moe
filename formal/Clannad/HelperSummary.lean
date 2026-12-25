import Clannad.Ports
import Clannad.Generated.Program

namespace Clannad.Ports
open Generated

private def limit : Slot := ⟨.f,1121⟩
private def pos : Slot := ⟨.f,1122⟩
private def counter : Slot := ⟨.f,1123⟩

def start (r : Store) (enabled : Bool) (names : NameMode) : State :=
  {cursor := some ⟨9071,30⟩, regs := r, syscomEnabled := enabled, names}

def output (r : Store) : Store :=
  (r.write pos (max (r.read pos - 20) (r.read limit))).write counter (r.read counter + 1)

def body (r : Store) := List.replicate
  (if r.read pos - 20 < r.read limit then 6 else 5) Action.advance

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem overwrite (s : Store) (k : Slot) (x y : Int) :
    (s.write k x).write k y = s.write k y := by
  unfold Store.write
  split <;> simp [List.filter_filter]

/-- A single symbolic clamp handles both branches and all callers. -/
theorem helper_summary (r : Store) (on : Bool) (n : NameMode) :
    summary program (start r on n) (body r) .advance =
      some (.returned {cursor := some ⟨9071,36⟩, regs := output r, names := n}) := by
  let t := r.write pos (r.read pos - 20)
  let mid : State := {cursor := some ⟨9071,32⟩, regs := t, names := n, syscomEnabled := false}
  have test : inner program 0 mid .advance =
      some {mid with cursor := some ⟨9071, if r.read pos - 20 < r.read limit then 33 else 34⟩} := by
    have step : transition program mid .advance = some (if truth (decide (t.read pos < t.read limit)) != 0 then
        {mid with cursor := some ⟨9071,33⟩} else {mid with cursor := some ⟨9071,34⟩}) := rfl
    unfold inner
    rw [step]
    simp [t,Store.read_write,show limit ≠ pos by decide,truth]
    by_cases h : r.read pos - 20 < r.read limit <;> simp [h,mid]
  unfold body
  split
  · rename_i lt
    simp only [lt, ↓reduceIte] at test
    change ((inner program 0 mid .advance).bind (fun u =>
      balanced program 0 u [.advance,.advance,.advance])).bind (fun v =>
        v.cursor.bind fun _ => boundary program v .advance) = _
    rw [test]
    let w := t.write pos (t.read limit)
    change some (Port.returned {cursor := some ⟨9071,36⟩, regs := w.write counter (w.read counter + 1), names := n}) = _
    simp [w,t,Store.read_write,show limit ≠ pos by decide,show counter ≠ pos by decide,
      overwrite,output,Int.max_eq_right (Int.le_of_lt lt)]
  · rename_i ge
    simp only [ge, ↓reduceIte] at test
    change ((inner program 0 mid .advance).bind (fun u =>
      balanced program 0 u [.advance,.advance])).bind (fun v =>
        v.cursor.bind fun _ => boundary program v .advance) = _
    rw [test]
    change some (Port.returned {cursor := some ⟨9071,36⟩, regs := t.write counter (t.read counter + 1), names := n}) = _
    simp [t,Store.read_write,show counter ≠ pos by decide,output,Int.max_eq_left (by omega : r.read limit ≤ r.read pos - 20)]

theorem helper_bind (r : Store) (on : Bool) (n : NameMode) (d : Cursor)
    (tail : List Cursor) (k : State → Option State) :
    (replay program (frame (start r on n) (d :: tail)) (body r ++ [.advance])).bind
      (fun t => if t.cursor.isSome then k t else some t) =
      k {cursor := some d, stack := tail, regs := output r, names := n} :=
  call_bind (helper_summary r on n) d tail k

/-- Instantiate the summary directly at any call site, including callers
inside another routine. The saved PC is derived from the actual call. -/
theorem helper_call {s : State} {c : Cursor} {line : Nat}
    (cur : s.cursor = some c)
    (site : program.fetch c = some ⟨line,.call 9071 30⟩) (continuation : List Action) :
    replay program s (.advance :: (body s.regs ++ [.advance] ++ continuation)) =
      replay program {s with cursor := some {c with pc := c.pc + 1}, regs := output s.regs, syscomEnabled := true} continuation := by
  have ret := helper_bind s.regs s.syscomEnabled s.names {c with pc := c.pc+1} s.stack some
  have id : (fun t : State => if t.cursor.isSome then some t else some t) = some := by
    funext t; simp
  rw [id,Option.bind_some] at ret
  have step : transition program s .advance =
      some (frame (start s.regs s.syscomEnabled s.names) ({c with pc := c.pc+1} :: s.stack)) := by
    simp [transition,cur,site,execute,frame,start]
  rw [replay,step,Option.some_bind,replay_append,ret]
  rfl

end Clannad.Ports
