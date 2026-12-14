import Lean.Data.Json

/-! Control-flow semantics for retained Steam records. Raw offsets can address
inert records. Fetch resolves them within the same scene, including on return. -/

namespace Steam

structure Loc where
  scene : String
  pc : Nat
  deriving Repr, DecidableEq, BEq

inductive Cmp where
  | eq | ne | le
  deriving Repr, DecidableEq, BEq

inductive Op where
  | jump (target : Loc)
  | transfer (scene : String)
  | call (target : Loc)
  | ret
  | menu (key count : Nat)
  | branch (key : Nat) (cmp : Cmp) (goal : Int) (target : Loc)
  | set (key : Nat) (value : Int)
  | add (key : Nat) (delta : Int)
  | copy (dst src : Nat)
  | exit
  | stop
  deriving Repr, DecidableEq, BEq

structure Row where
  loc : Loc
  op : Op
  after : Nat
  deriving Repr, DecidableEq, BEq

abbrev Program := Loc → Option Row

/-- Lower bound in the source rows ordered by scene, then numeric offset. -/
def buildProgram (rows : Array Row) : Program := fun atPc => Id.run do
  let mut lo := 0
  let mut hi := rows.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let some row := rows[mid]? | return none
    if row.loc.scene < atPc.scene ||
        (row.loc.scene == atPc.scene && row.loc.pc < atPc.pc) then
      lo := mid + 1
    else
      hi := mid
  let some row := rows[lo]? | return none
  return if row.loc.scene == atPc.scene then some row else none

structure State where
  pc : Loc
  regs : Nat → Int
  stack : List Loc := []

structure Answer where
  menu : Loc
  index : Nat

inductive Result where
  | next (s : State)
  | exited (s : State)

def step (p : Program) (s : State) (answer : Option Answer := none) : Option Result := do
  let r ← p s.pc
  let next := { s with pc := ⟨r.loc.scene, r.after⟩ }
  let write := fun (k : Nat) (v : Int) =>
    Result.next { next with regs := fun i => if i = k then v else s.regs i }
  match r.op, answer with
  | .menu k count, some a =>
    guard (a.menu == r.loc && a.index < count)
    return write k a.index
  | .menu .., none | _, some _ => none
  | .call t, _ => return .next { s with pc := t, stack := next.pc :: s.stack }
  | .ret, _ =>
    let addr :: rest := s.stack | none
    return .next { s with pc := addr, stack := rest }
  | .jump t, _ => return .next { s with pc := t }
  | .transfer scene, _ => return .next { s with pc := ⟨scene, 0⟩ }
  | .set k v, _ => return write k v
  | .add k v, _ => return write k (s.regs k + v)
  | .copy dst src, _ => return write dst (s.regs src)
  | .branch k cmp goal t, _ =>
    let pass := match cmp with
      | .eq => s.regs k == goal
      | .ne => s.regs k != goal
      | .le => decide (s.regs k ≤ goal)
    return .next (if pass then next else { s with pc := t })
  | .exit, _ =>
    guard s.stack.isEmpty
    return .exited { s with pc := r.loc }
  | .stop, _ => none

/-- Decode a retained row. The compiler emits signed deltas for subtraction. -/
def decodeRow (j : Lean.Json) : Except String Row := do
  let #[scene, pc, op, arg, after] ← j.getArr? | throw "Invalid row shape"
  let scene ← scene.getStr?
  let pc ← pc.getNat?
  let after ← after.getNat?
  unless pc < after do throw s!"Invalid record extent at {scene}+{pc}"
  let code ← op.getNat?
  let op ← match code, arg with
    | 15, _ | 271, _ => pure (.jump ⟨scene, ← arg.getNat?⟩)
    | 277, _ => pure (.transfer (← arg.getStr?))
    | 278, .arr #[name, target] => pure (.call ⟨← name.getStr?, ← target.getNat?⟩)
    | 279, .null | 281, .null => pure .ret
    | 296, .arr #[key, count] =>
      let count ← count.getNat?
      if count == 0 then throw "Empty menu"
      pure (.menu (← key.getNat?) count)
    | 275, .arr #[key, cmp, goal, target] =>
      let cmp : Cmp ← match ← cmp.getStr? with
        | "==" => pure .eq
        | "!=" => pure .ne
        | "<=" => pure .le
        | other => throw s!"Unsupported comparison {other}"
      pure (.branch (← key.getNat?) cmp (← goal.getInt?) ⟨scene, ← target.getNat?⟩)
    | 257, .arr #[key, value] => pure (.set (← key.getNat?) (← value.getInt?))
    | 259, .arr #[key, delta] | 260, .arr #[key, delta] =>
      pure (.add (← key.getNat?) (← delta.getInt?))
    | 256, .arr #[dst, src] => pure (.copy (← dst.getNat?) (← src.getNat?))
    | 793, .null => pure .exit
    | 25, .null => pure .stop
    | _, _ => throw s!"Unsupported record {code} at {scene}+{pc}"
  return ⟨⟨scene, pc⟩, op, after⟩

end Steam
