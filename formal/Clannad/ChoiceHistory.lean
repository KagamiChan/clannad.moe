import Clannad.GuideHistory
import Clannad.Verify.EventNecessity

namespace Clannad.Verify.ChoiceHistory
open EventNecessity Solver

private def possible (keys : List Nat) (z : Frame) (x : Expr × Bool) :=
  (eval (read keys z.regs) x.1).all fun v => (v != 0) == x.2

private def matchesGuard (g : Graph) (keys : List Nat) (z : Frame) (u : Observation) :=
  z.pc == g.vertex u.cursor && u.branch.all (possible keys z) && u.scope.all (possible keys z)

private def monitor (o : Observation) (skip : Bool) (keys : List Nat) : Query :=
  {steps := #[#[{o with action := none}]], prior := some o, skipped := skip, keys}

/-- No terminal goals in the exclusion query: close the entire backwards cone,
including continuations after the test. Every possible guard hit must carry
a matching last answer, or an absent visit when explicitly permitted. -/
def check (p : Program) (g : Graph) (o : Observation) (skip : Bool) (gs : Array Observation)
    (keys : List Nat) (live : Array Bool) (fs : Frames) :=
  gs.all (fun u => live[g.vertex u.cursor]?.getD false) &&
  checkExclusion p g #[] (monitor o skip keys) live fs &&
  fs.toList.all fun z => z.ready || !gs.any (matchesGuard g keys z)

variable {p : Program} {g : Graph} {o u : Observation} {skip : Bool} {gs : Array Observation}
  {keys : List Nat} {live : Array Bool} {fs : Frames} {s : State} {xs : History}

private theorem possible_of_hit {z : Frame} (agree : ∀ k v, read keys z.regs k = some v → s.regs.read k = v)
    {x : Option (Expr × Bool)} (hit : x.all (fun (e,b) => (e.eval s.regs != 0) == b) = true) :
    x.all (possible keys z) = true := by
  cases x with
  | none => rfl
  | some pair =>
    cases h : eval (read keys z.regs) pair.1 with
    | none => simp [possible,h]
    | some v => simpa [possible,h,eval_sound agree h] using hit

/-- Every concrete entry prefix that matches the scoped branch has the
declared last scoped answer. Absence is allowed only for a bypass card. -/
theorem check_sound (ok : check p g o skip gs keys live fs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (mem : u ∈ gs) (hit : u.matches s .advance = true) :
    (match lastVisit #[o] xs with
      | none => skip
      | some (v,i) => o.matches v (.choose i)) = true := by
  simp only [check,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,List.all_eq_true,
    Std.HashSet.mem_toList] at ok
  simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨z,hz,pc,agree,last⟩ := monitor_sound ok.1.2 entry r names run hit.1.1.1.1 (ok.1.1 u mem)
  have seen : gs.any (matchesGuard g keys z) = true :=
    Array.any_eq_true'.mpr ⟨u,mem,by simp [matchesGuard,pc,possible_of_hit agree hit.1.2,
      possible_of_hit agree hit.2]⟩
  exact last (by simpa [seen] using ok.2 z hz)

private def reads (o : Observation) :=
  (o.branch.toList ++ o.scope.toList).flatMap fun x =>
    (readSlots x.1).filterMap fun k => if k.bank == .f then some k.index else none

/-- Additional volatile dependencies of indirect writes and route joins.
These hints affect precision only. The closed table is rechecked from scratch. -/
private def extra : Cursor → List Nat
  | ⟨1004,107⟩ => [111,112,114]
  | ⟨4503,109⟩ => [412]
  | ⟨3415,43⟩ => [300]
  | ⟨3423,110⟩ => [306]
  | ⟨416,135⟩ => [204]
  | ⟨4417,152⟩ => [404]
  | ⟨6728,182⟩ => [24,25,26,27]
  | ⟨6727,37⟩ | ⟨1003,26⟩ => [9,11,17,18]
  | ⟨6421,49⟩ => [9]
  | _ => []

private def slice (o : Observation) (gs : Array Observation) (answer : Slot) :=
  let via := gs.toList.flatMap fun u => match u.cursor with
    | ⟨424,314⟩ => [214,215,218]
    | ⟨426,217⟩ => [11]
    | _ => []
  (answer.index :: reads o ++ gs.toList.flatMap reads ++ extra o.cursor ++ via).eraseDups

/-- Abstract presence prevents a vacuous certificate from masking a missing
arm. It never supplies a positive witness: the concrete replay is mandatory. -/
def certify (p : Program) (g : Graph) (o : Observation) (skip : Bool) (gs : Array Observation) :=
  match (p.fetch o.cursor).map Instr.op, o.action with
  | some (.menu k os), some (.choose i) =>
    let keys := slice o gs k
    let live := predecessors g (gs.map fun (u : Observation) => g.vertex u.cursor)
    i < os.size && (candidate p g #[] (monitor o skip keys) live).any fun (fs : Frames) =>
      let seen := fun b => fs.toList.any fun z => z.visited == b && gs.any (matchesGuard g keys z)
      check p g o skip gs keys live fs && seen true && (!skip || seen false)
  | _, _ => false

theorem certify_sound (ok : certify p g o skip gs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (mem : u ∈ gs) (hit : u.matches s .advance = true) :
    (match lastVisit #[o] xs with
      | none => skip
      | some (v,i) => o.matches v (.choose i)) = true := by
  unfold certify at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Option.any] at ok
  split at ok <;> simp only [Bool.and_eq_true,Bool.false_eq_true,and_false] at ok
  exact check_sound ok.2.1.1 entry r names run mem hit

/-- Shared predicates, default arms with other entrances, and indirect
effects still requiring context outside the projection. Keep both sides
of these physical forks on replay. Never infer eligibility from whether
a candidate happened to succeed. -/
private def contextual (menu guard : Cursor) : Bool :=
  match menu, guard with
  | ⟨2422,113⟩, ⟨425,176⟩ | ⟨4423,210⟩, ⟨4508,136⟩
  | ⟨423,482⟩, ⟨6426,493⟩ | ⟨417,345⟩, ⟨6428,259⟩
  | ⟨6426,679⟩, ⟨6430,1140⟩ | ⟨6428,184⟩, ⟨6430,1140⟩
  | ⟨7100,96⟩, ⟨422,103⟩ | ⟨3422,288⟩, ⟨423,44⟩
  | ⟨1002,0⟩, ⟨1003,24⟩ | ⟨2422,528⟩, ⟨424,12⟩
  | ⟨6423,347⟩, ⟨6424,246⟩ | ⟨418,204⟩, ⟨2511,357⟩
  | ⟨415,696⟩, ⟨2511,383⟩ => true
  | _, _ => false

/-- One binary physical menu, a current-run last answer and no additional
history exclusion. Multi-site and loaded visits keep their replay checks. -/
def audit (p : Program) (g : Graph) (c : Catalog) (n : Guide.Node) : Option Bool := do
  guard (!usesSchoolSave c n && (excludedOptions c n).isEmpty)
  let .ok (os,gs) := historyAnchors p c n | return false
  -- A shared option can belong to two menus even when only one of them
  -- has a physical anchor for this arm. Such a fork is still multi-site.
  let some ref := n.choiceRef | return false
  guard ((c.menuPairs.filter (·.2 == ref.nodeId)).size ≤ 1)
  let [o] := os.toList | none
  -- On a multi-way menu the named sibling comparison need not exclude
  -- every unnamed third option. Retain its original fork obligation.
  let some (.menu _ options) := (p.fetch o.cursor).map Instr.op | return false
  guard (options.size == 2)
  guard (!gs.any fun u => contextual o.cursor u.cursor)
  return certify p g o (n.includesSkipped == some true) gs

end Clannad.Verify.ChoiceHistory
