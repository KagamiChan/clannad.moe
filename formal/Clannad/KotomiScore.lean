import Clannad.GlobalInvariants
import Clannad.FormulaTruth

/-!
Each site owns one opportunity per run. The approach regions below are
untrusted certificates. The VM scan checks their closure at every edge,
including both continuations of a call. The induction carries this fact
through arbitrary return stacks and discards the log on title transitions.
-/
namespace Clannad.Verify.KotomiScore
open GlobalInvariants

abbrev score := Slot.mk .f impressionCounter
private abbrev met := Slot.mk .f 400
private abbrev first := Cursor.mk 4415 168
private abbrev low := Cursor.mk 4512 615

def sites : List Cursor :=
  [first, ⟨4419,236⟩, ⟨4419,350⟩, ⟨4420,353⟩, ⟨4421,572⟩, ⟨4429,134⟩, ⟨4505,144⟩]

def inc := Op.set score (.bin .add (.read score) (.lit 1))
private def perfect := Expr.bin .eq (.read score) (.lit 7)
private def offer := Expr.bin .or (.bin .eq (.read ⟨.f,414⟩) (.lit 1))
  (.bin .le (.read score) (.lit 5))

def gates : List (Cursor × Op) := [
  (⟨4505,340⟩,.test offer 386), (⟨4505,431⟩,.test perfect 448),
  (⟨4512,15⟩,.test perfect 26), (⟨4512,582⟩,.test perfect 615),
  (low,.test (.bin .le (.read score) (.lit 6)) 631)]

def reads : Op → Bool
  | .set _ e | .test e _ => (Solver.readSlots e).contains score
  | _ => false

-- An unspent site is required on its approach, including saved return PCs.
-- The first visit can be deferred to April 16 only while F[400] is zero.
private def before (w c : Cursor) : Bool :=
  (c.scene == w.scene && c.pc ≤ w.pc && (w.scene != 4421 || 258 ≤ c.pc)) ||
  (414 ≤ c.scene && c.scene ≤ 424 &&
    (if w == first then c.scene == 414 ||
      (c.scene == 415 && (c.pc ≤ 216 || (339 ≤ c.pc && c.pc ≤ 375))) ||
      (c.scene == 416 && 178 ≤ c.pc && c.pc ≤ 192)
    else if w.scene ≤ 4421 then c.scene < w.scene - 4000 ||
      (c.scene == w.scene - 4000 && c.pc ≤
        (if w.scene == 4419 then 200 else if w.scene == 4420 then 24 else 176))
    else true)) ||
  (4424 ≤ c.scene && c.scene < w.scene)

-- Reserve the site in outer frames even before the April 16 guard is known.
private def reserve (w c : Cursor) :=
  before w c || (w == first && (c.scene == 415 || (c.scene == 416 && c.pc ≤ 177)))

-- After 4415:168, returning to the caller requires the write at 4415:218.
-- Until then, F[400] may still be zero despite the recorded increment.
private def pending (c : Cursor) :=
  c.scene == 4415 && 169 ≤ c.pc && c.pc ≤ 218

private def guardMet := Expr.bin .eq (.read met) (.lit 0)

private def link (c d : Cursor) (fresh below grant : Bool) :=
  (c != first || pending d) && (!pending c || !fresh) &&
  (d != low || below) &&
  (!pending c || pending d || grant) &&
  sites.all fun w =>
    (!reserve w d || reserve w c) &&
    (!before w d || (c != w && (before w c || (w == first && fresh))))

private def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

private def flow (c : Cursor) : Op → Bool
  | .test e pc => link c (next c) (e == guardMet) false false &&
      link c ⟨c.scene,pc⟩ false (e == perfect) false
  | .go pc => link c ⟨c.scene,pc⟩ false false false
  | .jump id pc => link c ⟨id,pc⟩ false false false
  | .call id pc => !pending c && link c ⟨id,pc⟩ false false false &&
      link c (next c) false false false &&
      sites.all fun w => !reserve w ⟨id,pc⟩ || !before w (next c)
  | .ret => !pending c
  | .returnmenu => true
  | .set k e => link c (next c) false false (k == met && e == .lit 1)
  | _ => link c (next c) false false false

private def legal (c : Cursor) (o : Op) :=
  (if sites.contains c then o == inc else
    o.destination != some score && (!reads o || gates.contains (c,o))) &&
  (o.destination != some met || o == .set met (.lit 1)) &&
  flow c o

private def atPC (sc pc : Nat) (i : Instr) := legal ⟨sc,pc⟩ i.op
private def packed (sc b n : Nat) :=
  (List.range n).all fun j => legal ⟨sc,b+j⟩ (.nar none)

def closed (p : Program) :=
  p.mode != score && p.entries.all (fun e => !(Solver.readSlots e.guard).contains score) &&
  p.promotions.all (fun e => !(Solver.readSlots e.guard).contains score) &&
  (sites.map (·,inc) ++ gates).all (fun z => (p.fetch z.1).map Instr.op == some z.2) &&
  checkProgramAt p atPC packed

variable {p : Program} {c : Cursor} {i : Instr} {s t : State} {a : Action}

private theorem checked (ok : closed p = true) (fetch : p.fetch c = some i) :
    legal c i.op = true := by
  refine checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 ?_ fetch
  intro sc b n q h lo hi line serial
  have e := List.all_eq_true.mp h (q-b) (List.mem_range.mpr (by omega))
  exact (show b + (q-b) = q by omega) ▸ e

theorem location (ok : closed p = true) {o : Op} (mem : (c,o) ∈ sites.map (·,inc) ++ gates) :
    ∃ i, p.fetch c = some i ∧ i.op = o :=
  Option.map_eq_some.mp (eq_of_beq (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 (c,o) mem))

theorem census (ok : closed p = true) (fetch : p.fetch c = some i) :
    (i.op.destination = some score ↔ c ∈ sites) ∧
    (c ∈ sites → i.op = inc) ∧
    (reads i.op = true ↔ c ∈ sites ∨ (c,i.op) ∈ gates) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked ok fetch)).1).1
  by_cases m : c ∈ sites <;> simp [m] at h ⊢
  · rw [h]; exact ⟨rfl,rfl,rfl⟩
  · exact ⟨h.1, fun r => h.2.resolve_left (by simp [r]),
      List.all_eq_true.mp (by decide : gates.all (fun z => reads z.2) = true) (c,i.op)⟩

-- A callee that may still score reserves that opportunity in its caller.
-- In particular the caller cannot offer the same site again on return.
private def Stack (w : Cursor) (used : Prop) : List Cursor → Prop
  | [] => True
  | d :: ds => (used → before w d = false) ∧ d ≠ low ∧
      Stack w (used ∨ reserve w d = true) ds

private theorem weaken {w : Cursor} {u v : Prop} {ds : List Cursor}
    (h : Stack w u ds) (le : v → u) : Stack w v ds := by
  induction ds generalizing u v with
  | nil => trivial
  | cons d ds ih => exact ⟨h.1 ∘ le,h.2.1,ih h.2.2 (Or.imp_left le)⟩

private structure Safe (w : Cursor) (used : Prop) (c : Cursor) (stk : List Cursor) (r : Store) : Prop where
  past : used → before w c = false
  mark : used → w = first → pending c = false → r.read met = 1
  saved : Stack w (used ∨ reserve w c = true) stk
  bound : c = low → r.read score ≠ 7

private theorem self_before {w : Cursor} (m : w ∈ sites) : before w w = true :=
  List.all_eq_true.mp (by decide : sites.all (fun w => before w w) = true) w m

private theorem self_reserve {w : Cursor} (m : w ∈ sites) : reserve w w = true :=
  Bool.or_eq_true_iff.mpr (.inl (self_before m))

private theorem no_repeat {w : Cursor} {u : Prop} {stk : List Cursor} {r : Store}
    (h : Safe w u c stk r) (m : w ∈ sites) (e : c = w) : ¬u :=
  fun hu => by have z := h.past hu; rw [e,self_before m] at z; contradiction

private theorem carry {w d : Cursor} {u : Prop} {stk : List Cursor} {r r' : Store}
    {fresh below grant : Bool}
    (m : w ∈ sites) (h : Safe w u c stk r)
    (edge : link c d fresh below grant = true)
    (zero : fresh → r.read met = 0) (lt : below → r'.read score ≠ 7)
    (set : grant → r'.read met = 1) (keep : r.read met = 1 → r'.read met = 1) :
    Safe w (u ∨ c = w) d stk r' := by
  simp [link] at edge
  have atW := edge.2 w m
  refine ⟨?_,?_,weaken h.saved ?_,fun e => lt (edge.1.1.2.resolve_left (fun ne => ne e))⟩
  · exact fun used => atW.2.resolve_right fun ⟨ne,src⟩ =>
      let old := used.resolve_right ne
      src.elim (fun b => by simp [h.past old] at b) fun ⟨eq,f⟩ =>
        have on := h.mark old eq (edge.1.1.1.2.resolve_right (by simp [f]))
        by simp [zero f] at on
  · exact fun used eq out => edge.1.2.elim (fun src =>
      keep (h.mark (used.resolve_right fun e =>
        edge.1.1.1.1.elim (fun ne => ne (e.trans eq)) (by simp [out]))
        eq (src.resolve_right (by simp [out])))) set
  · exact fun v => v.elim (Or.imp_right fun e => e.symm ▸ self_reserve m)
      fun rsv => .inr (atW.1.resolve_left (by simp [rsv]))

private theorem reserved {w d : Cursor} (m : w ∈ sites) (e : link c d false false false = true)
    (hr : reserve w d = true) : reserve w c = true := by
  simp [link] at e
  exact (e.2 w m).1.resolve_left (by simp [hr])

private theorem move {w : Cursor} {u : Prop} {o : Op} {d : Cursor}
    (m : w ∈ sites) (h : Safe w u c s.stack s.regs)
    (ex : execute p s c o a = some t) (cur : t.cursor = some d)
    (ok : legal c o = true) : Safe w (u ∨ c = w) d t.stack t.regs := by
  revert cur ok
  apply execute_cases ex <;> simp only [legal,Bool.and_eq_true,Op.destination,flow,
    title, Option.some.injEq,reduceCtorEq, false_implies, implies_true] <;> intros
  all_goals rename_i pos valid; try subst d
  case set r e =>
    have wr := valid.1.2
    simp at wr
    refine carry m h valid.2 (by simp) (by simp) ?_ ?_
    · simp +contextual [Store.read_write,Expr.eval]
    · rcases wr with ne | ⟨rfl,rfl⟩
      · simp [Store.read_write,Ne.symm ne]
      · simp [Store.read_write,Expr.eval]
  all_goals try exact carry m h valid.2 (by simp) (by simp) (by simp) id
  all_goals try
    have wr := valid.1.2
    simp [inc] at wr
    exact carry m h valid.2 (by simp) (by simp) (by simp)
      (by simp [Store.read_write,Ne.symm wr])
  case test e pc =>
    split at pos <;> cases pos
    · rename_i take
      rw [if_pos take]
      exact carry m h valid.2.1 (fun eq => by
        rw [eq_of_beq eq] at take
        simpa [guardMet,Expr.eval,truth] using take) (by simp) (by simp) id
    · rename_i skip
      rw [if_neg skip]
      exact carry m h valid.2.2 (by simp) (fun eq => by
        rw [eq_of_beq eq] at skip
        simpa [perfect,Expr.eval,truth] using skip) (by simp) id
  case call id pc =>
    have dst := carry m h valid.2.1.1.2 (by simp) (by simp) (by simp) (fun x => x)
    have cont := carry m h valid.2.1.2 (by simp) (by simp) (by simp) (fun x => x)
    have sep := List.all_eq_true.mp valid.2.2 w m
    simp at sep
    refine ⟨dst.past,dst.mark,⟨?_,?_,?_⟩,dst.bound⟩
    · exact fun b => b.elim cont.past (fun r => sep.resolve_left (by simp [r]))
    · have e := valid.2.1.2
      simp [link] at e
      exact e.1.1.2
    · exact weaken h.saved fun v => v.elim
        (fun b => b.elim (Or.imp_right fun e => e.symm ▸ self_reserve m)
          (fun r => .inr (reserved m valid.2.1.1.2 r)))
        (fun r => .inr (reserved m valid.2.1.2 r))
  case ret =>
    cases st : s.stack <;> simp [st] at pos
    rename_i head rest
    subst head
    rw [st] at h
    have ne : c ≠ w := fun eq => by
      subst c
      simp [m,inc] at valid
    exact ⟨fun b => h.saved.1 (.inl (b.resolve_right ne)),
      fun b e _ => h.mark (b.resolve_right ne) e (by simpa using valid.2),
      weaken h.saved.2.2 (Or.imp_left fun b => .inl (b.resolve_right ne)),
      fun e => absurd e h.saved.2.1⟩

/-- A live instruction either adds exactly one or leaves the score untouched.
Returning to the title ends the run, including a legal interruption. -/
theorem frame (ok : closed p = true) (fetch : p.fetch c = some i)
    (ex : execute p s c i.op a = some t) (live : t.cursor ≠ none) :
    t.regs.read score = s.regs.read score + if c ∈ sites then 1 else 0 := by
  by_cases m : c ∈ sites
  · rw [(census ok fetch).2.1 m] at ex
    cases a <;> simp [execute,inc] at ex
    subst t
    simp [m,Store.read_write,Expr.eval]
  · have ne := mt (census ok fetch).1.mp m
    simp only [m,↓reduceIte,Int.add_zero]
    revert live ne
    apply execute_cases (motive := fun o _ z => z.cursor ≠ none → o.destination ≠ some score →
      z.regs.read score = s.regs.read score) ex <;> simp only [title,Op.destination,Store.read_write,ne_eq,Option.some.injEq]
    all_goals intros; try contradiction
    all_goals first | trivial | split <;> simp_all

theorem reset (r : Store) :
    Store.read (r.filter (·.1.bank == .g)) score = 0 := by
  exact congrArg (·.getD 0) (Store.lookupFilter r (·.bank == .g) score)

def record (s t : State) (xs : List Cursor) :=
  match s.cursor, t.cursor with
  | some c, some _ => if c ∈ sites then c :: xs else xs
  | _, _ => []

/-- All legal prefixes, including interrupts and subsequent entries.
The log records actual executed sites in reverse order without deduplication. -/
inductive History (p : Program) : State → List Cursor → Prop where
  | start (s : State) (idle : s.cursor = none) (zero : s.regs.read score = 0) : History p s []
  | enter (e : Entry) (entry : e ∈ p.entries) (names : NameMode) (r : Store) :
      History p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} []
  | step {s t xs} : History p s xs → Step p s t → History p t (record s t xs)

private structure Inv (s : State) (xs : List Cursor) : Prop where
  exactScore : s.regs.read score = xs.length
  unique : xs.Nodup
  listed : xs ⊆ sites
  safe : ∀ c, s.cursor = some c → ∀ w ∈ sites, Safe w (w ∈ xs) c s.stack s.regs

private theorem idleInv (cur : s.cursor = none) (zero : s.regs.read score = 0) : Inv s [] :=
  ⟨zero, List.nodup_nil, List.nil_subset _, by simp [cur]⟩

private theorem entryInv (e : Entry) (names : NameMode) (r : Store) :
    Inv {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} [] := by
  refine ⟨reset _, List.nodup_nil,List.nil_subset _,?_⟩
  rintro d hd w _
  cases hd
  exact ⟨by simp,by simp,trivial,by simp [low]⟩

private theorem invariant {xs : List Cursor} (ok : closed p = true)
    (run : History p s xs) : Inv s xs := by
  induction run with
  | start _ cur z => exact idleInv cur z
  | enter e _ names r => exact entryInv e names r
  | @step s t xs _ step ih =>
    rcases splitStep step with ⟨e,_,cur,rfl⟩ | ⟨c,i,a,cur,hf,ex⟩
    · simp only [record,cur]
      exact entryInv e s.names s.regs
    · cases dest : t.cursor with
      | none =>
        have hmode : score ≠ p.mode := by
          simp only [closed,Bool.and_eq_true,bne_iff_ne] at ok
          exact Ne.symm ok.1.1.1.1
        simp only [record,cur,dest]
        apply idleInv dest
        have eff := transfer (w := fun _ _ => true) (edge := fun _ _ => true)
          (push := fun _ _ => true) ex (by cases i.op <;> rfl) (by cases i.op <;> rfl)
        cases eff <;> try contradiction
        exact (titleUpdate_read_ne hmode).trans (reset _)
      | some d =>
        simp only [record,cur,dest]
        have eq := frame ok hf ex (by simp [dest])
        have safe := ih.safe c cur
        refine ⟨?_,?_,?_,?_⟩
        · split <;> simp_all only [ih.exactScore,List.length_cons,Int.natCast_add,Int.natCast_one,
            ↓reduceIte,Int.add_zero]
        · split
          · rename_i m
            exact List.nodup_cons.mpr ⟨no_repeat (safe c m) m rfl,ih.unique⟩
          · exact ih.unique
        · split
          · exact List.cons_subset.mpr ⟨by assumption,ih.listed⟩
          · exact ih.listed
        · intro y pos w m
          have h := move m (safe w m) ex pos (checked ok hf)
          split
          · simpa only [List.mem_cons,or_comm,eq_comm] using h
          · rename_i no
            simpa [show c ≠ w from fun e => no (e.symm ▸ m)] using h

private theorem size {xs ys : List Cursor} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    have bound := ih tail (ys := ys.erase x) fun {z} hz =>
      (List.mem_erase_of_ne (show z ≠ x from fun eq => fresh (eq ▸ hz))).mpr (rest hz)
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem accumulator {xs : List Cursor} (ok : closed p = true) (run : History p s xs) :
    xs.Nodup ∧ xs ⊆ sites ∧ s.regs.read score = xs.length ∧
    0 ≤ s.regs.read score ∧ s.regs.read score ≤ 7 := by
  have h := invariant ok run
  have le : xs.length ≤ 7 := size h.unique h.listed
  exact ⟨h.unique,h.listed,h.exactScore,by rw [h.exactScore]; omega⟩

theorem histories {names : NameMode} (run : Reachable p {names} s) :
    ∃ xs, History p s xs := by
  refine run.invariant (P := fun t => ∃ xs, History p t xs) ?_ ⟨[],.start _ rfl rfl⟩
  exact fun _ _ step ⟨_,h⟩ => ⟨_,.step h step⟩

private theorem formulaHistory {cards : List CardSite} {m : Choices} {es : FormulaEvents}
    (run : FormulaTruth.Run p cards s m es) : ∃ xs, History p s xs := by
  induction run with
  | start e entry names r => exact ⟨[],.enter e entry names r⟩
  | step _ _ ex _ ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨_,.step h ⟨_,ex⟩⟩

/-- At a certified checklist arm, the guide counts distinct executed sites. -/
theorem checklist {g : Solver.Graph} {q : FormulaTruth.Query} {m : Choices} {es : FormulaEvents}
    {z : CardSite} {b : Bool} {n : Nat} {items : Array Guide.ConditionFormula}
    (ok : closed p = true) (cert : FormulaTruth.check p g q = true)
    (counter : q.counter = some score) (formula : q.formula = .atLeast n items)
    (run : FormulaTruth.Run p q.cards s m es) (arm : (z,b) ∈ q.arms)
    (hit : z.site.matches s .advance = true) :
    let ev : FormulaEvents := {FormulaTruth.collect (FormulaTruth.earlier q.cards z.site.order)
      s .advance m es with regs := s.regs.filter (·.1.bank == .g)}
    ∃ xs, History p s xs ∧ xs.Nodup ∧ xs ⊆ sites ∧ FormulaTruth.points ev items = xs.length := by
  obtain ⟨xs,h⟩ := formulaHistory run
  have inv := invariant ok h
  exact ⟨xs,h,inv.unique,inv.listed,
    ((FormulaTruth.check_exact cert run arm hit).2 _ _ _ counter formula).symm.trans inv.exactScore⟩

def threshold (c : Cursor) (r : Store) (n : Nat) :=
  if c == ⟨4505,340⟩ then r.read ⟨.f,414⟩ == 1 || n ≤ 5
  else if c == low then decide (n ≤ 6) else n == 7

/-- Exact branch and destination at each of the five consumers. -/
theorem gate {xs : List Cursor} {e : Expr} {pc : Nat} (ok : closed p = true)
    (run : History p s xs) (cur : s.cursor = some c) (mem : (c,Op.test e pc) ∈ gates) :
    transition p s .advance =
      some {s with cursor := some (if threshold c s.regs xs.length then next c else {c with pc})} := by
  obtain ⟨i,hf,op⟩ := location ok (List.mem_append_right _ mem)
  have eq := (invariant ok run).exactScore
  simp only [transition,cur,hf,op,Option.bind_eq_bind,Option.some_bind,execute,Option.pure_def]
  have test : (e.eval s.regs != 0) = threshold c s.regs xs.length := by
    simp [gates] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [threshold,offer,perfect,Expr.eval,truth,eq,low]
    all_goals apply Bool.eq_iff_iff.mpr; simp; omega
  rw [test]
  split <;> rfl

-- Eight constructive lower bounds. Only non-default choices are listed.
-- Fuel limits witness replay only, never the universal induction above.
private def pick (n : Nat) : Cursor → Bool
  | ⟨4415,137⟩ => n < 7
  | ⟨4419,16⟩ => n < 6
  | ⟨4420,259⟩ => n < 5
  | ⟨4419,273⟩ => 4 ≤ n
  | ⟨4421,557⟩ => 3 ≤ n
  | ⟨4429,26⟩ => 2 ≤ n
  | ⟨4505,86⟩ => n < 1
  | ⟨3415,43⟩ | ⟨415,587⟩ | ⟨4420,196⟩ | ⟨4430,358⟩ | ⟨4503,109⟩
  | ⟨4504,200⟩ | ⟨4505,350⟩ | ⟨4510,113⟩ | ⟨4511,207⟩ | ⟨4511,373⟩ => true
  | _ => false

private def input (p : Program) (n : Nat) (s : State) : Action :=
  match s.cursor with
  | none => .enter 0
  | some c => match (p.fetch c).map Instr.op with
    | some (.menu ..) => .choose (if pick n c then 1 else 0)
    | _ => .advance

private def witness (p : Program) (n : Nat) : Nat → State → List Cursor → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | k+1, s, c::cs =>
    if s.cursor == some c then s.regs.read score == n && witness p n k s cs
    else (transition p s (input p n s)).any fun t => witness p n k t (c::cs)

private theorem witness_sound {k n : Nat} {goals : List Cursor}
    (h : witness p n k s goals = true) (mem : c ∈ goals) :
    ∃ t, Reachable p s t ∧ t.cursor = some c ∧ t.regs.read score = n := by
  induction k generalizing s goals <;> cases goals <;> try contradiction
  rename_i k ih d ds
  rw [witness] at h
  split at h
  · obtain ⟨val,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨s,.refl _,eq_of_beq (by assumption),eq_of_beq val⟩
    · exact ih rest tail
  · cases e : transition p s (input p n s) with
    | none => simp [e] at h
    | some u =>
      obtain ⟨t,path,cur,val⟩ := ih (s := u) (by simpa [e] using h) mem
      exact ⟨t,.cons ⟨_,e⟩ path,cur,val⟩

def limit (c : Cursor) := if c == low then 6 else 7

private def goals (n : Nat) := (gates.map Prod.fst).filter fun c => n ≤ limit c

def check (p : Program) :=
  closed p && (List.range 8).all fun n => witness p n 16000 {} (goals n)

theorem gateLimit {xs : List Cursor} (ok : closed p = true) (run : History p s xs)
    (cur : s.cursor = some c) : s.regs.read score ≤ limit c := by
  have le := (accumulator ok run).2.2.2.2
  have ne := ((invariant ok run).safe c cur first (by decide)).bound
  unfold limit
  split
  · rename_i eq
    have := ne (eq_of_beq eq)
    omega
  · omega

theorem spectrum {o : Op} (ok : check p = true) (mem : (c,o) ∈ gates) (n : Nat) :
    (∃ t, Reachable p {} t ∧ t.cursor = some c ∧ t.regs.read score = n) ↔ n ≤ limit c := by
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · rintro ⟨t,path,cur,val⟩
    obtain ⟨xs,run⟩ := histories path
    have := gateLimit valid run cur
    omega
  · intro le
    have lt : n < 8 := by unfold limit at le; split at le <;> omega
    exact witness_sound (List.all_eq_true.mp seen n (List.mem_range.mpr lt))
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,decide_eq_true le⟩)

end Clannad.Verify.KotomiScore
