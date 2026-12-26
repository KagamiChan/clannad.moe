import Clannad.FreshFlag
import Clannad.SchoolArchive
import Clannad.GuideHistory
import Clannad.Verify.EventNecessity

namespace Clannad.Verify.ChoiceHistory
open EventNecessity Solver

private def possible (keys : List Nat) (z : Frame) (x : Expr × Bool) :=
  (eval (read keys z.regs) x.1).all fun v => (v != 0) == x.2

private def matchesGuard (g : Graph) (keys : List Nat) (z : Frame) (u : Observation) :=
  z.pc == g.vertex u.cursor && u.branch.all (possible keys z) && u.scope.all (possible keys z)

private def monitor (os : MenuStep) (ex : Array MenuStep) (skip : Bool) (keys : List Nat) : Query :=
  {steps := #[os.map fun o => {o with action := none}], prior := os, excluded := ex, skipped := skip, keys}

/-- No terminal goals in the exclusion query: close the entire backwards cone,
including continuations after the test. Every possible guard hit must carry
a matching last answer, or an absent visit when explicitly permitted. -/
def check (p : Program) (g : Graph) (os : MenuStep) (ex : Array MenuStep) (skip : Bool) (gs : Array Observation)
    (keys : List Nat) (live : Array Bool) (fs : Frames) :=
  gs.all (fun u => live[g.vertex u.cursor]?.getD false) &&
  checkExclusion p g #[] (monitor os ex skip keys) live fs &&
  fs.toList.all fun z => z.ready || z.blocked || !gs.any (matchesGuard g keys z)

variable {p : Program} {g : Graph} {os : MenuStep} {ex : Array MenuStep} {u : Observation} {skip : Bool} {gs : Array Observation}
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
theorem check_sound (ok : check p g os ex skip gs keys live fs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (mem : u ∈ gs) (hit : u.matches s .advance = true) :
    allowsHistory ex {current := xs} → (match lastVisit os xs with
      | none => skip
      | some (v,i) => os.any fun o => o.matches v (.choose i)) = true := by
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
  | ⟨415,214⟩ => [803]
  | ⟨423,270⟩ => [215,11,9,213,214]
  | ⟨7100,96⟩ => [610,612,11,501,500,213]
  | ⟨6422,45⟩ | ⟨6422,445⟩ | ⟨423,482⟩ | ⟨6423,347⟩ => [11,9]
  | ⟨417,345⟩ => [203,204]
  | ⟨6428,184⟩ => [829]
  | ⟨3422,288⟩ => [320]
  | ⟨1002,0⟩ => [128]
  | ⟨423,102⟩ => [213,11]
  | ⟨2422,113⟩ => [213,214,218,215,9]
  | ⟨2422,528⟩ => [9,213,214]
  | ⟨2423,625⟩ => [215,11,213,9,214]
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
def certify (p : Program) (g : Graph) (os : MenuStep) (ex : Array MenuStep) (skip : Bool) (gs : Array Observation) :=
  let keys := ((os ++ ex.flatten).toList.flatMap fun o =>
    match (p.fetch o.cursor).map Instr.op with
    | some (.menu k _) => slice o gs k
    | _ => []).eraseDups
  let live := predecessors g (gs.map fun (u : Observation) => g.vertex u.cursor)
  let valid := fun (o : Observation) => match (p.fetch o.cursor).map Instr.op, o.action with
    | some (.menu _ opts), some (.choose i) => decide (i < opts.size)
    | _, _ => false
  !os.isEmpty && ex.all (!·.isEmpty) && (os ++ ex.flatten).all valid &&
    (candidate p g #[] (monitor os ex skip keys) live).any fun fs =>
      let seen := fun b => fs.toList.any fun z => !z.blocked && z.visited == b && gs.any (matchesGuard g keys z)
      check p g os ex skip gs keys live fs && seen true && (!skip || seen false)

theorem certify_sound (ok : certify p g os ex skip gs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (mem : u ∈ gs) (hit : u.matches s .advance = true) :
    allowsHistory ex {current := xs} → (match lastVisit os xs with
      | none => skip
      | some (v,i) => os.any fun o => o.matches v (.choose i)) = true := by
  unfold certify at ok
  simp only [Bool.and_eq_true,Option.any] at ok
  split at ok <;> simp only [Bool.and_eq_true,Bool.false_eq_true,and_false] at ok
  exact check_sound ok.2.1.1 entry r names run mem hit

/-! The archive checker supplies the accepted overwrite and restoration.
Pull each guard back to the school save decision and prove its inputs are
immutable after restoration, even through calls and ending dispatches. -/

private def afterStory : Fence where
  terminal c := (c.scene == 6800 && c.pc ≥ 14) || [7200,6801,6802,6803].contains c.scene
  helper sc := sc > 6800 || sc == 3001 || sc == 444
  jumps := true

private def archivePoint : Cursor := ⟨6514,340⟩

private def archived (k : Slot) :=
  SchoolArchive.pairs.any fun x => k == ⟨.f,x.1⟩

private def frozen (p : Program) (k : Slot) :=
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    i.op.destination != some k || !(afterStory.terminal ⟨sc,pc⟩ || afterStory.helper sc))
    (fun _ _ _ => true)

private theorem frozen_sound {k : Slot} (safe : frozen p k) (closed : afterStory.check p)
    {start : State} (pos : start.cursor = some ⟨6800,14⟩) (path : Run p start xs s) :
    s.regs.read k = start.regs.read k := by
  suffices afterStory.Trapped s ∧ s.regs.read k = start.regs.read k from this.2
  induction path with
  | nil => exact ⟨afterStory.trapped pos (by decide),rfl⟩
  | @snoc ys u v a _ inside move stay ih =>
    refine ⟨(afterStory.check_sound closed ih.1 ⟨a,move⟩).resolve_right
      (by rintro rfl; contradiction),?_⟩
    rw [← ih.2]
    obtain ⟨c,pc,_⟩ := ih.1
    cases f : p.fetch c <;> simp [transition,pc,f] at move
    rename_i i
    have no : i.op.destination ≠ some k := by
      have rule := GlobalInvariants.checkProgramAt_sound safe (by intros; rfl) f
      intro eq
      simp [eq] at rule
      exact afterStory.outside pc rule.1 rule.2 ih.1
    revert no stay
    apply execute_cases (motive := fun op _ t => t.cursor.isSome = true →
      op.destination ≠ some k → t.regs.read k = u.regs.read k) move <;> intros
    case ret => split at * <;> first | contradiction | rfl
    all_goals try first | rfl | contradiction | split <;> first | rfl | contradiction
    all_goals rename_i ne; simp [Op.destination] at ne; simp [Store.read_write,Ne.symm ne]

private def source (u : Observation) := {u with cursor := archivePoint,action := none}

private def copies (p : Program) := SchoolArchive.pairs.enum.all fun (i,x) =>
  (p.fetch ⟨6514,351+i⟩).any (·.op == .set ⟨.g,x.2⟩ (.read ⟨.f,x.1⟩)) &&
  (p.fetch ⟨6800,i⟩).any (·.op == .set ⟨.f,x.1⟩ (.read ⟨.g,x.2⟩))

def certifySchool (p : Program) (g : Graph) (os : MenuStep) (skip : Bool) (gs : Array Observation) :=
  let valid := fun k => archived k && frozen p k
  copies p && afterStory.check p &&
    gs.all (fun z => z.branch.all (fun x => Ending.readsOnly valid x.1) &&
      z.scope.all (fun x => Ending.readsOnly valid x.1)) &&
    certify p g os #[] skip (gs.map source)

private theorem loaded {start t : State} {ys : History}
    (ok : certifySchool p g os skip gs)
    (pos : s.cursor = some archivePoint) (beginAt : start.cursor = some ⟨6800,14⟩)
    (same : ∀ x ∈ SchoolArchive.pairs, start.regs.read ⟨.f,x.1⟩ = s.regs.read ⟨.f,x.1⟩)
    (path : Run p start ys t) (mem : u ∈ gs) (hit : u.matches t .advance) :
    (source u).matches s .advance := by
  simp only [certifySchool,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  have eq : ∀ k, (archived k && frozen p k) = true → s.regs.read k = t.regs.read k := by
    intro k h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,hx,loc⟩ := List.any_eq_true.mp a
    rw [frozen_sound b ok.1.1.2 beginAt path,beq_iff_eq.mp loc,same x hx]
  have agree (e : Option (Expr × Bool))
      (valid : e.all (fun x => Ending.readsOnly (fun k => archived k && frozen p k) x.1)) :
      e.all (fun x => (x.1.eval s.regs != 0) == x.2) = e.all (fun x => (x.1.eval t.regs != 0) == x.2) := by
    cases e with
    | none => rfl
    | some pair => simp [Ending.eval_eq_on_reads (e := pair.1) eq valid]
  obtain ⟨br,scope⟩ := ok.1.2 u mem
  simp only [Observation.matches,Bool.and_eq_true] at hit
  simp [source,Observation.matches,pos,agree _ br,agree _ scope,hit.1.2,hit.2]

/-- Compose with the independent SchoolArchive certificate from SaveBindings.
The accepted school run owns the loaded choices. Declining an overwrite
does not transfer ownership to the declining run. -/
theorem certifySchool_sound (ok : certifySchool p g os skip gs)
    {school : Guide.SchoolSave} {gate : Expr} (archive : SchoolArchive.check p school archivePoint gate)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some archivePoint) (answer : Bool)
    (accept : SchoolArchive.overwrite school (gate.eval s.regs != 0) answer) :
    ∃ t, SchoolArchive.Run p s (SchoolArchive.replies (gate.eval s.regs != 0) answer) t ∧
      transition p t .advance = some (title p t) ∧
      (gate.eval (title p t).regs ≠ 0 → ∃ a b,
        transition p (title p t) (.enter 1) = some a ∧ SchoolArchive.Run p a [] b ∧
        b.cursor = some ⟨6800,14⟩ ∧ ∀ ys v, Run p b ys v → ∀ z ∈ gs, z.matches v .advance →
          (match lastVisit os xs with
           | none => skip
           | some (w,i) => os.any fun o => o.matches w (.choose i)) = true) := by
  obtain ⟨t,path,exit,_,saved⟩ := SchoolArchive.save_sound archive pos answer
  refine ⟨t,path,exit,?_⟩
  intro enabled
  obtain ⟨a,b,enter,restore,start,readBack⟩ := SchoolArchive.restore_sound archive (s := title p t) rfl enabled
  refine ⟨a,b,enter,restore,start,?_⟩
  intro ys v suffix z mem hit
  have same : ∀ x ∈ SchoolArchive.pairs, b.regs.read ⟨.f,x.1⟩ = s.regs.read ⟨.f,x.1⟩ := by
    intro x hx
    rw [readBack x hx,saved x hx,if_pos accept]
  exact certify_sound (Bool.and_eq_true_iff.mp ok).2 entry r names run
    (Array.mem_map.mpr ⟨z,mem,rfl⟩) (loaded ok pos start same suffix mem hit) (by simp [allowsHistory])

/-- Some default arms admit other entrances, and several physical
answers can produce the same predicate (notably the joint F126 test).
Keep these specific forks on replay. Eligibility never depends on whether
the abstract search succeeded. -/
private def shared (o u : Observation) : Bool := Id.run do
  let some (.choose i) := o.action | return false
  let some (e,b) := u.branch | return false
  return match o.cursor, u.cursor with
  | ⟨423,288⟩, ⟨1517,74⟩ | ⟨6423,434⟩, ⟨1517,74⟩
  | ⟨6425,425⟩, ⟨1517,74⟩ => true
  | ⟨6424,20⟩, ⟨1517,74⟩ => !b
  | ⟨7100,96⟩, ⟨6800,4356⟩ => i == 1 && b
  | ⟨423,482⟩, ⟨6800,7375⟩ | ⟨423,482⟩, ⟨6426,493⟩
  | ⟨6423,347⟩, ⟨6424,246⟩ | ⟨415,696⟩, ⟨2511,383⟩ => i == 1 && !b
  | ⟨425,474⟩, ⟨425,724⟩ => (i == 0 || i == 2) && b
  | ⟨2423,625⟩, ⟨2424,234⟩ => (i == 0 || i == 2) && !b
  | ⟨422,51⟩, ⟨423,120⟩ => i == 0 && b && e == .bin .eq (.read ⟨.f,813⟩) (.lit 0)
  | ⟨4423,210⟩, ⟨4508,136⟩ | ⟨418,204⟩, ⟨2511,357⟩ => i == 0 && b
  | ⟨419,123⟩, ⟨2511,357⟩ => i < 2 && !b
  | _, _ => false

/-- A partial sibling declaration compares only the named alternatives.
It makes no assertion about unnamed answers or unpaired physical sites. -/
private def partialFork (p : Program) (c : Catalog) (n : Guide.Node) (o : Observation) : Bool := Id.run do
  let some (.menu _ opts) := (p.fetch o.cursor).map Instr.op | return false
  let some ref := n.choiceRef | return false
  let unpaired := c.menuPairs.any fun (menu,opt) => opt == ref.nodeId &&
    (c.goals[menu]?.getD #[]).any fun site =>
      !(c.goals[opt]?.getD #[]).any (fun a => a.cursor == site.cursor)
  if opts.size ≤ 2 && !unpaired then return false
  let some sectionId := c.sectionsByNode[n.id]? | return false
  let some ch := c.chapters[sectionId]? | return false
  return siblingDeclared p c ch n && (unpaired || ch.edges.any fun edge =>
    edge.to == n.id && (c.nodes[edge.fromId]?).any (·.kind == "condition") &&
      (ch.edges.filter (·.fromId == edge.fromId)).size < opts.size)

/-- Check every scoped physical anchor together, including excluded
histories and accepted school saves. None denotes a replay-only fork. -/
def audit (p : Program) (g : Graph) (c : Catalog) (n : Guide.Node) : Option Bool := do
  let .ok (os,gs) := historyAnchors p c n | return false
  guard (!os.any fun o => partialFork p c n o || gs.any (shared o))
  let ex := excludedOptions c n
  let skip := n.includesSkipped == some true
  if usesSchoolSave c n then
    guard ex.isEmpty
    return certifySchool p g os skip gs
  return certify p g os ex skip gs

end Clannad.Verify.ChoiceHistory
