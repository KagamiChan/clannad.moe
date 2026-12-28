import Clannad.SaveMeta
import Clannad.FormulaTruth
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
  fs.toList.all fun z => z.ready || z.blocker.isSome || !gs.any (matchesGuard g keys z)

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
  | ⟨415,696⟩ => [1,216,218,215,11]
  | ⟨6424,20⟩ => [11,9]
  | ⟨6425,425⟩ => [128,20]
  | ⟨415,214⟩ => [803]
  | ⟨423,270⟩ => [215,11,9,213,214]
  | ⟨7100,96⟩ => [610,612,11,501,500,213,214]
  | ⟨6422,45⟩ | ⟨6422,445⟩ => [11,9]
  | ⟨423,482⟩ => [11,9,215,214]
  | ⟨6423,347⟩ => [11,9,320]
  | ⟨4423,210⟩ => [410,215,214,213,11,9]
  | ⟨422,51⟩ => [11,213,320]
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

/-- Check all physical option anchors, including variants not used by
the replay witness. -/
def selectable (p : Program) (o : Observation) :=
  match (p.fetch o.cursor).map Instr.op,o.action with
  | some (.menu _ opts),some (.choose i) => decide (i < opts.size)
  | _,_ => false

theorem selectable_sound {o : Observation} {i : Nat} (ok : selectable p o)
    (act : o.action = some (.choose i)) (pos : s.cursor = some o.cursor) :
    ∃ k, transition p s (.choose i) =
      some {s with cursor := some {o.cursor with pc := o.cursor.pc+1},regs := s.regs.write k i} := by
  unfold selectable at ok
  rw [act] at ok
  split at ok <;> try contradiction
  rename_i k opts j eq a
  cases a
  obtain ⟨ins,f,op⟩ := Option.map_eq_some.mp eq
  exact ⟨k,by simp [transition,pos,f,op,execute,guard,of_decide_eq_true ok]⟩

/-- Abstract presence prevents a vacuous certificate from masking a missing
arm. It never supplies a positive witness: the concrete replay is mandatory. -/
def certify (p : Program) (g : Graph) (os : MenuStep) (ex : Array MenuStep) (skip : Bool) (gs : Array Observation) :=
  let keys := ((os ++ ex.flatten).toList.flatMap fun o =>
    match (p.fetch o.cursor).map Instr.op with
    | some (.menu k _) => slice o gs k
    | _ => []).eraseDups
  let live := predecessors g (gs.map fun (u : Observation) => g.vertex u.cursor)
  !os.isEmpty && ex.all (!·.isEmpty) && (os ++ ex.flatten).all (selectable p) &&
    (candidate p g #[] (monitor os ex skip keys) live).any fun fs =>
      let seen := fun b => fs.toList.any fun z => !z.blocker.isSome && z.visited == b && gs.any (matchesGuard g keys z)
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

def certifySchool (p : Program) (g : Graph) (os : MenuStep) (skip : Bool) (gs : Array Observation) :=
  let valid := fun k => archived k && frozen p k
  SchoolArchive.copies p && afterStory.check p &&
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

/-- Pull an actual loaded guard back to the decision in the accepted
school run. No adjacency of the school and AFTER STORY runs is needed. -/
theorem school_session_sound (ok : certifySchool p g os skip gs)
    {cards q m es l c} (inv : SchoolArchive.Consistent p cards q s m es l)
    (pos : s.cursor = some c) (story : SchoolArchive.after c.scene)
    (past : c.scene = 6800 → 14 ≤ c.pc)
    (mem : u ∈ gs) (hit : u.matches s .advance) :
    ∃ ys, m.loaded = some ys ∧
      (match lastVisit os ys with
       | none => skip
       | some (w,i) => os.any fun o => o.matches w (.choose i)) = true := by
  obtain ⟨r,ys,⟨v,h,f,w,_,_,_,origin,rfl,rfl,_,_⟩,eq,b,atB,_,_,same,suffix,_⟩ :=
    (SchoolArchive.after_sound inv pos story past).2
  obtain ⟨a,loc,⟨e,entry,regs,names,run⟩,agree⟩ := origin
  exact ⟨_,eq,certify_sound (Bool.and_eq_true_iff.mp ok).2 entry regs names run
    (Array.mem_map.mpr ⟨u,mem,rfl⟩)
    (loaded ok loc atB (fun x hx => (same x hx).trans (agree x hx)) suffix mem hit)
    (by simp [allowsHistory])⟩

/-- One observation identity for a union of producers. Observe the flag
before processing any events at the target instruction. -/
def producers (sites : List Observation) (targets : List Cursor) (e : Expr) (on : Bool)
    (keys : List Nat) : FormulaTruth.Query :=
  let cards := sites.map fun site => ({id := "producer",site} : CardSite)
  let arms := targets.flatMap fun cursor => [true,false].map fun b =>
    (({id := "test",site := {cursor,scope := some (e,b)}} : CardSite),b == on)
  {formula := .observed ⟨"","producer"⟩, cards, arms, keys}

/-- Exact disjunction, not individual necessity. At any target the
predicate has its designated polarity iff a producer has been observed. -/
theorem producers_sound {sites : List Observation} {targets : List Cursor} {e : Expr} {on : Bool}
    {m : Choices} {h : FormulaEvents} {pos : Cursor}
    (ok : FormulaTruth.check p g (producers sites targets e on keys))
    (run : FormulaTruth.Run p (producers sites targets e on keys).cards s m h)
    (mem : pos ∈ targets) (atTarget : s.cursor = some pos) :
    (h.current.observed.contains "producer" || h.loaded.observed.contains "producer") =
      ((e.eval s.regs != 0) == on) := by
  let b := e.eval s.regs != 0
  let z : CardSite := {id := "test",site := {cursor := pos,scope := some (e,b)}}
  have arm : (z,b == on) ∈ (producers sites targets e on keys).arms :=
    List.mem_flatMap.mpr ⟨pos,mem,List.mem_map.mpr ⟨b,by cases b <;> simp,rfl⟩⟩
  have hit : z.site.matches s .advance := by simp [z,b,Observation.matches,atTarget]
  have eq := FormulaTruth.check_sound ok run arm hit
  have empty (cs : List CardSite) : cs.filter (fun _ => false) = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp)
  simpa [empty,producers,z,Observation.order,FormulaTruth.earlier,FormulaTruth.collect,evalFormula,b] using eq

/-- The same event observation can be pulled back to the accepted
school save. The archive theorem supplies equality at restoration. -/
def stableArchive (p : Program) (k : Slot) :=
  SchoolArchive.copies p && archived k && afterStory.check p && frozen p k

theorem stableArchive_sound {k : Slot} (ok : stableArchive p k) {start : State}
    (pos : start.cursor = some ⟨6800,14⟩) (path : Run p start xs s)
    (r : Store) (same : ∀ x ∈ SchoolArchive.pairs, start.regs.read ⟨.f,x.1⟩ = r.read ⟨.f,x.1⟩) :
    s.regs.read k = r.read k := by
  simp only [stableArchive,Bool.and_eq_true] at ok
  obtain ⟨x,hx,loc⟩ := List.any_eq_true.mp ok.1.1.2
  rw [frozen_sound ok.2 ok.1.2 pos path,beq_iff_eq.mp loc,same x hx]

/-- Event-only conditions. For persistent flags arbitrary initial G
precludes inferring an earlier run. Check the complete writer set instead.
For compound tests certify the referenced input, not the entire formula. -/
def eventAudit (p : Program) (g : Graph) (c : Catalog) (n : Guide.Node) (ref : Guide.Ref) :
    Option Bool := do
  let tests ← c.conditionTests[n.id]?
  let sites ← c.goals[ref.nodeId]?
  guard (!tests.isEmpty && !sites.isEmpty)
  let writers := eventWriters p c ref ++ menuOptionWriters p c n ref
  -- The unique-writer lookup disappears if a second write is inserted.
  -- Keep the mapped menu-to-event binding mandatory in that case too.
  let menuEvent := sites.any (fun o => o.cursor == ⟨4418,493⟩) &&
    tests.all (fun (o,_) => [⟨419,199⟩,⟨419,107⟩,⟨420,23⟩].contains o.cursor)
  if menuEvent || !writers.isEmpty then
    return writers.any fun w =>
      let k := w.slot
      tests.all (fun (o,e) => (sensitiveGuard e k o 1).isSome) &&
      if k.bank == .g then SaveMeta.writers p k.index #[w.site.cursor]
      else
        let goals := if w.transfer.isSome then [archivePoint] else tests.toList.map (·.1.cursor)
        (!w.transfer.isSome || stableArchive p k) &&
          FormulaTruth.check p g (producers [w.site] goals (.bin .eq (.read k) (.lit 1)) true [1089,k.index,410])
  -- A carried predicate is meaningful only inside the target scope.
  let guards := carryGuards p c n ref
  guard (!guards.isEmpty)
  return guards.all fun u => u.branch.any fun (e,taken) =>
    let q := producers sites.toList [] e taken (reads u ++ sites.toList.flatMap reads).eraseDups
    let arms := [true,false].map fun b =>
      (({id := "test",site := {u with branch := some (e,b)}} : CardSite),b == taken)
    FormulaTruth.check p g {q with arms}

/-- The same predicate can encode multiple physical decisions. The
F126 counter has six increments, and F500 has two ways to enter the
same setter. A negative choice may still reach the positive test via
another contributor. Require its own polarity among the bound arms. -/
private def joint (p : Program) (g : Graph) (os : MenuStep) (gs : Array Observation)
    (sites : List (Cursor × Nat)) (goal : Cursor) (k : Nat) (on : Bool) :=
  let e := Expr.bin .eq (.read ⟨.f,k⟩) (.lit (if on then 1 else 0))
  let grants := sites.map fun (cursor,i) => ({cursor,action := some (.choose i)} : Observation)
  os.all (selectable p) && grants.all (selectable p) &&
  gs.all (fun u => u.cursor == goal && u.branch.any (·.1 == e)) &&
    os.all (fun o => sites.any fun (pos,i) => pos == o.cursor &&
      gs.any fun u => u.branch == some (e,(o.action == some (.choose i)) == on)) &&
    FormulaTruth.check p g (producers grants [goal] e on [1089,k])

/-- Equivalent answers of a three-way menu share a last-visit test.
The disjunction still rules out the remaining answer universally. -/
private def eitherAnswer (p : Program) (g : Graph) (os : MenuStep) (ex : Array MenuStep)
    (gs : Array Observation) (indices : List Nat) (absent : Bool) :=
  let group := os.flatMap fun o => indices.toArray.map fun i => {o with action := some (.choose i)}
  os.all (fun o => group.contains o) && certify p g group ex absent gs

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
  let ref ← n.choiceRef
  guard (!(c.goals[ref.nodeId]?.getD #[]).isEmpty && !(c.goals[n.id]?.getD #[]).isEmpty)
  let .ok (os,gs) := historyAnchors p c n | return false
  guard (!os.any (partialFork p c n))
  let ex := excludedOptions c n
  let skip := n.includesSkipped == some true
  if usesSchoolSave c n then
    guard ex.isEmpty
    return certifySchool p g os skip gs
  let some o := os[0]? | return false
  let some u := gs[0]? | return false
  let some (.choose i) := o.action | return false
  let some (_,b) := u.branch | return false
  match o.cursor,u.cursor with
  | _, ⟨1517,74⟩ =>
    if [⟨423,288⟩,⟨6423,434⟩,⟨6424,20⟩].contains o.cursor &&
        !(o.cursor.scene == 6424 && gs.size == 1 && (b || (reads u).contains 147)) then
      return i < 2 && joint p g os gs
        [(⟨423,288⟩,0),(⟨6423,434⟩,0),(⟨6424,20⟩,0),(⟨6425,425⟩,0),
         (⟨424,389⟩,0),(⟨425,80⟩,0)] u.cursor 126 false
  | ⟨418,204⟩, ⟨2511,357⟩ =>
    if b then return joint p g os gs [(⟨418,204⟩,0),(⟨419,123⟩,2)] u.cursor 500 true
  | ⟨425,474⟩, ⟨425,724⟩ => if b then return eitherAnswer p g os ex gs [0,2] false
  | ⟨2423,625⟩, ⟨2424,234⟩ => if !b then return eitherAnswer p g os ex gs [0,2] true
  | ⟨419,123⟩, ⟨2511,357⟩ => if !b then return eitherAnswer p g os ex gs [0,1] true
  | _, _ => pure ()
  return certify p g os ex skip gs

end Clannad.Verify.ChoiceHistory
