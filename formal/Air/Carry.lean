namespace Air.Carry

abbrev Registers := Nat → Int

def write (s : Registers) (dst : Nat) (value : Int) : Registers :=
  fun r => if r = dst then value else s r

/-- Execute consecutive COPY instructions in ascending destination order. -/
def copy (src dst : Nat) (s : Registers) : Nat → Registers
  | 0 => s
  | n + 1 =>
    let prev := copy src dst s n
    write prev (dst + n) (prev (src + n))

/-- AIR build 25389580, seen241+414302 through +415254, stride 14. -/
def save (s : Registers) := copy 1 12001 s 69

/-- Assumed restart at seen241+415282, conditional on entering the bird chapter. -/
def project (s : Registers) : Registers :=
  fun r => if 12001 ≤ r ∧ r ≤ 12069 then s r else 0

/-- seen163+32 through +1256, stride 18. -/
def restore (s : Registers) := copy 12001 1 s 69

private theorem copy_spec (src dst : Nat) (s : Registers) (n : Nat)
    (disjoint : src + n ≤ dst ∨ dst + n ≤ src) (r : Nat) :
    copy src dst s n r =
      if dst ≤ r ∧ r < dst + n then s (src + (r - dst)) else s r := by
  induction n generalizing r
  case succ n ih =>
    simp only [copy, write, ih (by omega)]
    (repeat' split) <;> first | rfl | omega | congr 1 <;> omega
  case zero => rw [copy, if_neg (by omega)]

theorem projected (s : Registers) (r : Nat) :
    project (save s) r = if 12001 ≤ r ∧ r ≤ 12069 then s (r - 12000) else 0 := by
  simp only [save, project, copy_spec 1 12001 s 69 (by decide)]
  split
  · rw [if_pos (by omega), show 1 + (r - 12001) = r - 12000 by omega]
  · rfl

theorem restored (s : Registers) (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 69) :
    restore (project (save s)) r = s r := by
  rw [restore, copy_spec 12001 1 _ 69 (by decide), if_pos (by omega), projected,
      if_pos (by omega), show 12001 + (r - 1) - 12000 = r by omega]

/-- The first menu (seen190+180382) skips +183028 on option 0.
Option 1 asks the second question, with listen at index 0. -/
inductive Performance where
  | accept
  | decline (followUp : Fin 2)
  deriving DecidableEq

/-- State at the join +193778. The selection register holds the last pick. -/
def july19 (s : Registers) : Performance → Registers
  | .accept => write (write s 6001 0) 18 1  -- +181254
  | .decline i =>
    let afterMenu := write (write s 6001 1) 6001 i.val
    if afterMenu 6001 = 0 then write afterMenu 19 1  -- +192216
    else write afterMenu 20 1  -- +193768

/-- At seen203+71548, a failed inequality jumps to +71578 and then
the menu. Fallthrough executes the jump at +71570 instead. -/
def birdBranch (s : Registers) : Nat :=
  if s 19 ≠ 1 then 83088 else 72298

/-- Conditional on reaching the guard. Missing history is not a clean save. -/
def july20 (history : Option Registers) : Option Nat :=
  history.map (fun saved => birdBranch (restore saved))

/-- Slice from the July choices through the two COPY blocks. Between the join
and save, and between restore and the guard, the pinned model has no other
writes to 19. This theorem does not establish reachability of either endpoint. -/
theorem detour_iff (s : Registers) (fresh : s 19 = 0) (pick : Performance) :
    july20 (some (project (save (july19 s pick)))) = some 72298 ↔ pick = .decline 0 := by
  simp only [july20, Option.map, birdBranch, restored _ 19 (by decide) (by decide)]
  cases pick <;> simp [july19, write, fresh]
  split <;> simp [write, fresh, Fin.ext_iff] <;> omega

inductive BirdEntry where
  | unverified
  | locked
  | admitted (history : Option Registers)

/-- Availability is external evidence. Even an admitted player may have
unknown saved registers. This interface does not infer a title unlock. -/
def birdEntry (available : Option Bool) (history : Option Registers) : BirdEntry :=
  match available with
  | none => .unverified
  | some false => .locked
  | some true => .admitted history

theorem admitted_iff (available : Option Bool) (history : Option Registers) :
    birdEntry available history = .admitted history ↔ available = some true := by
  cases available <;> simp [birdEntry]
  case some b => cases b <;> simp

end Air.Carry
