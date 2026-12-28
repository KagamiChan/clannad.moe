import Clannad.ComboCounter
import Clannad.GlobalInvariants
import Clannad.EntryReplay

namespace Clannad.ComboRecords
open ComboCounter GlobalInvariants Generated

def callers : List Cursor :=
  [⟨2417,97⟩,⟨2417,152⟩,⟨2418,198⟩,⟨2418,205⟩,⟨2424,90⟩,⟨2424,145⟩,⟨2511,434⟩,⟨2511,443⟩]

private def outside (sc pc : Nat) : Bool :=
  (sc != 9071 || pc < 84 || 101 < pc) && (sc != 2511 || pc < 435 || 436 < pc)

private def frame (k : Slot) (_ : Option Expr) :=
  k != current && k != steam && k != best

private def ordinary (sc pc : Nat) (op : Op) :=
  writes frame op && edges sc pc outside outside op

private def site (sc pc : Nat) (i : Instr) : Bool :=
  !outside sc pc ||
    (if sc == 2511 && pc == 253 then i.op == .set current (.lit 0)
     else if i.op == .call 9071 84 then callers.contains ⟨sc,pc⟩
     else ordinary sc pc i.op)

private def packed (sc b n : Nat) : Bool :=
  (sc != 9071 || b+n < 84 || 101 < b) &&
  (sc != 2511 || b+n ≤ 253 || (253 < b && b+n < 435) || 436 < b)

private def hit := Expr.bin .le (.lit 64) (.read score)
private def replayGuard := Expr.bin .and (.bin .eq (.read current) (.lit 1))
  (.bin .eq (.read ⟨.g,45⟩) (.lit 1))

/-- All instructions between the threshold and return, including the three
one-instruction subroutines. No narration or menu can interrupt settlement. -/
private def block : List Op :=
  [.ret,.ret,.ret,.test hit 92,.call 9071 83,
   .test (.bin .eq (.read steam) (.lit 0)) 89,.set steam (.lit 1),
   .set ⟨.g,123⟩ (.bin .add (.read ⟨.g,123⟩) (.lit 1)),
   .test (.bin .eq (.read ⟨.g,123⟩) (.lit 21)) 91,.set ⟨.g,102⟩ (.lit 1),.go 99,
   .test (.bin .eq (.read best) (.lit 0)) 95,.call 9071 81,.go 99,
   .test (.bin .lt (.read best) (.read score)) 98,.call 9071 82,.go 99,.call 9071 81,
   .test (.bin .lt (.read best) (.read score)) 101,.set best (.read score),.ret]

private def required : List (Cursor × Op) :=
  (block.enumFrom 81).map (fun (pc,op) => (⟨9071,pc⟩,op)) ++
  callers.map (fun c => (c,.call 9071 84)) ++
  [(⟨2511,253⟩,.set current (.lit 0)),(⟨2511,435⟩,.test hit 437),
   (⟨2511,436⟩,.set current (.lit 1)),(⟨417,237⟩,.test replayGuard 257)]

private def shape (p : Program) :=
  required.all fun (c,op) => (p.fetch c).map Instr.op == some op

def check (p : Program) :=
  shape p && checkProgramAt p site packed && frame p.mode none &&
  (p.fetch ⟨2511,254⟩).any fun i => match i.op with
    | .menu _ _ => true
    | _ => false

private theorem nar : ∀ sc b n q, packed sc b n = true → b ≤ q → q < b+n →
    ∀ line serial, site sc q ⟨line,.nar (some serial)⟩ = true := by
  simp [packed,site,ordinary,edges,writes,outside]
  intros
  omega

private theorem scanOK : checkProgramAt program site packed = true := by
  let f := fun s : Scene => certify (site s.id) (packed s.id) s.stream 0
  have h : program.sceneList.all f = true := by decide +kernel
  simpa only [f,certify_eq,checkProgramAt] using h

private theorem shapeOK : shape program = true := by decide +kernel

theorem generated_check : check program = true := by
  unfold check
  rw [shapeOK,scanOK]
  decide +kernel

private theorem instruction (i : Fin required.length) :
    (program.fetch required[i].1).map Instr.op = some required[i].2 :=
  eq_of_beq (List.all_eq_true.mp shapeOK _ (List.getElem_mem ..))

private def Settled (r : Store) : Prop :=
  (r.read steam = 1 ↔ 64 ≤ r.read best) ∧
  (r.read current = 1 → 64 ≤ r.read best) ∧
  (r.read steam = 0 ∨ r.read steam = 1) ∧ (r.read current = 0 ∨ r.read current = 1)

private def StackOK (xs : List Cursor) := ∀ x ∈ xs, outside x.scene x.pc = true

/-- While a call is settling, every legal next step must preserve the
record and lead back to a safe state. Only settled states can be titles. -/
private inductive Safe : State → Prop
  | ready {s} (law : Settled s.regs) (pos : s.cursor.all (fun c => outside c.scene c.pc) = true)
      (stk : StackOK s.stack) : Safe s
  | pending {s} (active : s.cursor ≠ none)
      (inc : ∀ t, Step program s t → s.regs.read best ≤ t.regs.read best)
      (go : ∀ t, Step program s t → Safe t) : Safe s

variable {s t : State} {c : Cursor}

private theorem force {op : Op} (pos : s.cursor = some c)
    (code : (program.fetch c).map Instr.op = some op)
    (go : ∀ a t, execute program s c op a = some t →
      s.regs.read best ≤ t.regs.read best ∧ Safe t) : Safe s := by
  obtain ⟨i,f,rfl⟩ := Option.map_eq_some.mp code
  suffices h : ∀ t, Step program s t → s.regs.read best ≤ t.regs.read best ∧ Safe t from
    .pending (by simp [pos]) (fun t e => (h t e).1) (fun t e => (h t e).2)
  rintro t ⟨a,h⟩
  exact go a t (by simpa [transition,pos,f] using h)

local macro "drive " i:num " using " op:term : tactic =>
  `(tactic| (
    apply force (op := $op) rfl (instruction ⟨$i,by decide⟩)
    intro a t h
    cases a <;> try contradiction
    simp [execute,Expr.eval,truth,hit] at h
    subst t
    constructor
    · first | exact Int.le_refl _ | (split <;> exact Int.le_refl _) |
        (simp [best,score,steam,current,Store.read_write] at * <;> omega)
  ))

private theorem finish (law : Settled s.regs) (stk : StackOK s.stack)
    (le : s.regs.read score ≤ s.regs.read best) :
    Safe {s with cursor := some ⟨2511,435⟩} := by
  drive 30 using .test hit 437
  split
  · drive 31 using .set current (.lit 1)
    refine .ready ?_ rfl stk
    simp [Settled,current,best,steam,score,Store.read_write] at *
    omega
  · exact .ready law rfl stk

private def Resume (d : Cursor) := outside d.scene d.pc = true ∨ d = ⟨2511,435⟩

private theorem leave {d : Cursor} (resume : Resume d) (stk : StackOK s.stack)
    (law : Settled s.regs) (le : s.regs.read score ≤ s.regs.read best) :
    Safe {s with cursor := some ⟨9071,101⟩, stack := d::s.stack} := by
  drive 20 using .ret
  rcases resume with h|rfl
  · exact .ready law h stk
  · exact finish (s := s) law stk le

private def Due (r : Store) :=
  (r.read steam = 1 ↔ 64 ≤ r.read best ∨ 64 ≤ r.read score) ∧
  (r.read current = 1 → 64 ≤ r.read best) ∧
  (r.read steam = 0 ∨ r.read steam = 1) ∧ (r.read current = 0 ∨ r.read current = 1)

private theorem update {d : Cursor} (resume : Resume d) (stk : StackOK s.stack)
    (due : Due s.regs) :
    Safe {s with cursor := some ⟨9071,99⟩, stack := d::s.stack} := by
  drive 18 using .test (.bin .lt (.read best) (.read score)) 101
  split
  · drive 19 using .set best (.read score)
    apply leave (s := {s with regs := s.regs.write best (s.regs.read score)}) resume stk
    all_goals simp [Due,Settled,best,steam,score,current,Store.read_write] at * <;> omega
  · unfold Due at due
    exact leave (s := s) resume stk (by unfold Settled; omega) (by omega)

private theorem aggregate {d : Cursor} (resume : Resume d) (stk : StackOK s.stack)
    (due : Due s.regs) :
    Safe {s with cursor := some ⟨9071,89⟩, stack := d::s.stack} := by
  drive 8 using .test (.bin .eq (.read ⟨.g,123⟩) (.lit 21)) 91
  split
  · drive 9 using .set ⟨.g,102⟩ (.lit 1)
    drive 10 using .go 99
    apply update (s := {s with regs := s.regs.write ⟨.g,102⟩ 1}) resume stk
    simpa [Due,best,steam,score,current,Store.read_write] using due
  · drive 10 using .go 99
    exact update (s := s) resume stk due

private theorem settle {d : Cursor} (resume : Resume d) (stk : StackOK s.stack)
    (law : Settled s.regs) :
    Safe {s with cursor := some entry, stack := d::s.stack} := by
  drive 3 using .test hit 92
  split
  · drive 4 using .call 9071 83
    drive 2 using .ret
    drive 5 using .test (.bin .eq (.read steam) (.lit 0)) 89
    split
    · drive 6 using .set steam (.lit 1)
      drive 7 using .set ⟨.g,123⟩ (.bin .add (.read ⟨.g,123⟩) (.lit 1))
      apply aggregate (s := {s with regs :=
        (s.regs.write steam 1).write ⟨.g,123⟩ ((s.regs.write steam 1).read ⟨.g,123⟩ + 1)}) resume stk
      simp [Due,Settled,best,steam,score,current,Store.read_write] at *
      omega
    · apply aggregate (s := s) resume stk
      unfold Settled at law
      unfold Due
      omega
  · have due : Due s.regs := by unfold Settled at law; unfold Due; omega
    drive 11 using .test (.bin .eq (.read best) (.lit 0)) 95
    split
    · drive 12 using .call 9071 81
      drive 0 using .ret
      drive 13 using .go 99
      exact update (s := s) resume stk due
    · drive 14 using .test (.bin .lt (.read best) (.read score)) 98
      split
      · drive 15 using .call 9071 82
        drive 1 using .ret
        drive 16 using .go 99
        exact update (s := s) resume stk due
      · drive 17 using .call 9071 81
        drive 0 using .ret
        exact update (s := s) resume stk due

private theorem advance (inv : Safe s) (step : Step program s t) :
    s.regs.read best ≤ t.regs.read best ∧ Safe t := by
  cases inv with
  | pending _ inc go => exact ⟨inc _ step,go _ step⟩
  | ready law pos stk =>
    rcases splitStep step with ⟨e,_,_,rfl⟩ | ⟨c,i,a,cur,f,ex⟩
    · refine ⟨?_,.ready ?_ (by simp [outside]) (by simp [StackOK])⟩ <;>
        simp [Settled,best,steam,current,Store.read_persistent] at * <;> assumption
    simp only [cur,Option.all_some] at pos
    have ok := checkProgramAt_sound scanOK nar f
    simp only [site,pos,Bool.not_true,Bool.false_or] at ok
    split at ok
    · rename_i eq
      simp at eq
      rw [eq_of_beq ok] at ex
      cases a <;> simp only [execute,Option.pure_def,reduceCtorEq,Option.some.injEq] at ex
      subst t
      refine ⟨?_,.ready ?_ ?_ stk⟩ <;>
        simp [Settled,Expr.eval,best,steam,current,Store.read_write,outside,eq.1,eq.2] at law ⊢ <;> omega
    split at ok
    · rename_i call
      rw [eq_of_beq call] at ex
      cases a <;> simp only [execute,Option.pure_def,reduceCtorEq,Option.some.injEq] at ex
      subst t
      refine ⟨Int.le_refl _,settle (s := s) ?_ stk law⟩
      have mem : c ∈ callers := by simpa using ok
      simp [callers] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr rfl
    simp only [ordinary,Bool.and_eq_true] at ok
    obtain ⟨wr,flow⟩ := ok
    cases transfer ex wr flow with
    | exit =>
      refine ⟨?_,.ready ?_ rfl (by simp [StackOK,title])⟩ <;>
        simp only [title,Settled,titleUpdate_read_ne (show best ≠ program.mode by decide),
          titleUpdate_read_ne (show steam ≠ program.mode by decide),
          titleUpdate_read_ne (show current ≠ program.mode by decide)] <;>
        simp [best,current,steam,Store.read_persistent,Settled] at law ⊢ <;> assumption
    | pop d rest h =>
      rw [h] at stk
      exact ⟨Int.le_refl _,.ready law (stk d (by simp)) (fun x m => stk x (by simp [m]))⟩
    | move d xs r sys dst push change =>
      have good : StackOK xs := fun x m => (push x m).elim (stk x) id
      rcases change with rfl | ⟨k,v,e,pass,_,rfl⟩
      · exact ⟨Int.le_refl _,.ready law dst good⟩
      simp [frame] at pass
      refine ⟨?_,.ready ?_ dst good⟩ <;>
        simp [Settled,Store.read_write,Ne.symm pass.1.1,Ne.symm pass.1.2,Ne.symm pass.2] at law ⊢ <;>
        assumption

private theorem invariant {names : NameMode} (reach : Reachable program {names} s) : Safe s :=
  reachableIndFrom reach (.ready (by simp [Settled,Store.read]) rfl (by simp [StackOK]))
    (fun _ step inv => (advance inv step).2)

/-- Every prefix of a fresh play, even mid-call, is a lower bound on
the high score after any further legal play, interrupts and retries. -/
theorem best_monotone {names : NameMode} (start : Reachable program {names} s)
    (more : Reachable program s t) : s.regs.read best ≤ t.regs.read best :=
  reachableIndFrom (P := fun u => s.regs.read best ≤ u.regs.read best) more
    (Int.le_refl _) (fun path step le =>
      Int.le_trans le (advance (invariant (reachableTrans start path)) step).1)

theorem title_records {names : NameMode} (reach : Reachable program {names} s)
    (atTitle : s.cursor = none) :
    (s.regs.read steam = 1 ↔ 64 ≤ s.regs.read best) ∧
    (s.regs.read current = 1 → s.regs.read steam = 1 ∧ 64 ≤ s.regs.read best) ∧
    (s.regs.read current = 0 ∨ s.regs.read current = 1) := by
  cases invariant reach with
  | pending active _ _ => exact (active atTitle).elim
  | ready law _ _ =>
    exact ⟨law.1,fun h => ⟨law.1.mpr (law.2.1 h),law.2.1 h⟩,law.2.2.2⟩

theorem replay_guard (pos : s.cursor = some ⟨417,237⟩) :
    transition program s .advance = some {s with cursor := some ⟨417,
      if s.regs.read current = 1 ∧ s.regs.read ⟨.g,45⟩ = 1 then 238 else 257⟩} := by
  have h : (program.fetch ⟨417,237⟩).map Instr.op = some (.test replayGuard 257) :=
    instruction ⟨32,by decide⟩
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp h
  simp [transition,pos,f,op,execute,replayGuard,Expr.eval,truth]
  split <;> split <;> simp_all

/-- The successful arm writes the bit, whereas the miss arm preserves
the previous value (zero after the reset). -/
private theorem attempt_result (pos : s.cursor = some ⟨2511,435⟩) :
    ∃ t, Reachable program s t ∧ t.cursor = some ⟨2511,437⟩ ∧
      t.regs.read current = (if 64 ≤ s.regs.read score then 1 else s.regs.read current) := by
  have h : (program.fetch ⟨2511,435⟩).map Instr.op = some (.test hit 437) :=
    instruction ⟨30,by decide⟩
  have g : (program.fetch ⟨2511,436⟩).map Instr.op = some (.set current (.lit 1)) :=
    instruction ⟨31,by decide⟩
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp h
  obtain ⟨j,w,set⟩ := Option.map_eq_some.mp g
  by_cases good : 64 ≤ s.regs.read score
  · have one : transition program s .advance = some {s with cursor := some ⟨2511,436⟩} := by
      simp [transition,pos,f,op,execute,hit,Expr.eval,truth,good]
    have two : transition program {s with cursor := some ⟨2511,436⟩} .advance =
        some {s with cursor := some ⟨2511,437⟩, regs := s.regs.write current 1} := by
      simp [transition,w,set,execute,Expr.eval]
    exact ⟨_,.cons (.act _ one) (.cons (.act _ two) (.refl _)),rfl,by simp [good,Store.read_write]⟩
  · have one : transition program s .advance = some {s with cursor := some ⟨2511,437⟩} := by
      simp [transition,pos,f,op,execute,hit,Expr.eval,truth,good]
    exact ⟨_,.cons (.act _ one) (.refl _),rfl,by simp [good]⟩

/-- The reset precedes the menu even if the player immediately interrupts. -/
theorem reset_menu (pos : s.cursor = some ⟨2511,253⟩) :
    transition program s .advance = some {s with cursor := some ⟨2511,254⟩, regs := s.regs.write current 0} := by
  have h : (program.fetch ⟨2511,253⟩).map Instr.op = some (.set current (.lit 0)) :=
    instruction ⟨29,by decide⟩
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp h
  simp [transition,pos,f,op,execute,Expr.eval]

/-- Compose the actual call, threshold, max, return and current-bit test.
A miss leaves the reset value unchanged. -/
private theorem attempt (pos : s.cursor = some ⟨2511,434⟩) (reset : s.regs.read current = 0) :
    ∃ t, Reachable program s t ∧ t.cursor = some ⟨2511,437⟩ ∧
      (t.regs.read current = 1 ↔ 64 ≤ s.regs.read score) := by
  have h : (program.fetch ⟨2511,434⟩).map Instr.op = some (.call 9071 84) :=
    instruction ⟨27,by decide⟩
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp h
  let start := {s with cursor := some entry, stack := ⟨2511,435⟩ :: s.stack}
  have enter : transition program s .advance = some start := by
    simp [start,entry,transition,pos,f,op,execute]
  have ok : counter program 1010 118 64 = true := by decide +kernel
  obtain ⟨u,⟨_,r⟩,cu,su,x,_,y,_⟩ := threshold_sound (s := start) ok rfl
  obtain ⟨v,⟨_,q⟩,cv,sv,_,z,_,w⟩ := record_sound ok cu
  have ret : (program.fetch ⟨9071,101⟩).map Instr.op = some .ret := instruction ⟨20,by decide⟩
  obtain ⟨j,g,o⟩ := Option.map_eq_some.mp ret
  let next := {v with cursor := some ⟨2511,435⟩, stack := s.stack}
  have back : transition program v .advance = some next := by
    simp [transition,cv,g,o,execute,sv,su,start,next]
  obtain ⟨t,path,endPos,val⟩ := attempt_result (s := next) rfl
  refine ⟨t,.cons (.act _ enter) (reachableTrans (replay_sound r)
    (reachableTrans (replay_sound q) (.cons (.act _ back) path))),endPos,?_⟩
  simp [val,next,w,x,z,y,start,reset]

/-- From any store at the reset, choosing the combo and advancing to
completion tests this attempt's score, regardless of the old record. -/
theorem reset_attempt (pos : s.cursor = some ⟨2511,253⟩) :
    ∃ menu chosen call t,
      transition program s .advance = some menu ∧
      transition program menu (.choose 0) = some chosen ∧
      Auto program chosen call ∧ call.cursor = some ⟨2511,434⟩ ∧
      call.regs.read current = 0 ∧ Reachable program call t ∧
      t.cursor = some ⟨2511,437⟩ ∧ (t.regs.read current = 1 ↔ 64 ≤ call.regs.read score) := by
  let menu := {s with cursor := some ⟨2511,254⟩, regs := s.regs.write current 0}
  have options : pair program ⟨2511,254⟩ 0 1 8 gates = true := by decide +kernel
  have ok : counter program 1010 118 64 = true := by decide +kernel
  obtain ⟨v,_,w,_,_,choose,_,_,_,_,run,atCall,bit,_⟩ :=
    pair_sound (s := menu) options ok rfl true
  have clear : w.regs.read current = 0 := by simp [bit,menu,Store.read_write]
  obtain ⟨t,path,stop,val⟩ := attempt atCall clear
  exact ⟨menu,v,w,t,reset_menu pos,choose,run,atCall,clear,path,stop,val⟩

/-! A concrete counterexample to the converse, starting from the
verified school clear. Only this existential claim uses replay. -/
open Generated.EntryWitness EntryBound LinearReplay
noncomputable section

private abbrev View := SceneView program
private def visits (v : View) (n : Nat) := v :: (List.replicate n [view9071,v]).flatten

private def route : List View :=
    [view414,view6900,view414,view415,view3415,view415,view4415] ++
    [view415,view2415,view415,view1,view415,view416,view6900] ++
    [view9054,view6900,view416,view3416,view416] ++ visits view2416 3 ++ [view416]
    ++ visits view2416 11 ++ [view416,view2416,view416,view417,view3417] ++
    [view417] ++ visits view2417 10 ++ [view417] ++ visits view2417 11 ++ [view417] ++ visits view2417 6
    ++ [view417,view3417,view417,view1417,view417,view418,view6900] ++
    [view9054,view6900,view418] ++ visits view2418 32 ++ [view418,view3418,view418]
    ++ [view1418,view418,view1418,view418,view2418,view418,view419] ++
    [view2419,view419,view3419,view9078,view3419,view9078,view3419] ++
    [view9078,view3419,view9078,view3419,view9078,view3419,view9078] ++
    [view3419,view9078,view3419,view419,view5418,view419,view2419] ++
    [view419,view420,view6900,view9054,view6900,view420,view421] ++
    [view2421,view421,view1421,view1001,view1421,view421,view2421] ++
    [view421,view422,view6900,view9054,view6900,view422,view2422] ++
    [view422,view2422,view422,view3422,view9078,view3422,view9078] ++
    [view3422,view9078,view3422,view9078,view3422,view9078,view3422] ++
    [view9078,view3422,view9072,view3422,view9078,view3422,view9078] ++
    [view3422,view9078,view3422,view9078,view3422,view9078,view3422] ++
    [view9078,view3422,view9078,view3422,view422,view2422,view422] ++
    [view423,view2423,view423,view1423,view423,view2423,view423] ++
    visits view2423 5 ++ [view423,view424,view6900,view9054,view6900,view424] ++
    visits view2424 38 ++ [view424,view2425,view2426,view2428,view2430] ++
    [view2501,view2502,view2503,view2505] ++ visits view2506 12 ++ visits view2507 6 ++
    [view2508,view2509,view2510] ++ visits view2511 20

private def rest : List View :=
    [view9071] ++ visits view2511 128 ++ [view2513] ++ visits view2514 3 ++ [view9999,view2514]

private def play (s : State) (vs : List View) (digits : Nat) := do
  let u ← transition program s (.enter 0)
  return (run Linear.machine vs u digits).1

private theorem play_sound {s t : State} {vs : List View} {digits : Nat}
    (dense : (vs.all fun v => LinearReplay.dense v.code) = true)
    (h : play s vs digits = some t) : Reachable program s t := by
  unfold play at h
  cases e : transition program s (.enter 0) with
  | none => simp [e] at h
  | some u =>
    obtain ⟨_,replayed,_⟩ := run_safe Linear.valid vs dense u digits
    simp [e] at h
    exact .cons (.act _ e) (h ▸ replay_sound replayed)

set_option maxRecDepth 100000

private theorem dense : ((route ++ rest).all fun v => LinearReplay.dense v.code) = true := by
  decide +kernel

-- Base-16 choices and dialog answers. The retry ends with an out-of-range
-- digit so the linear replay stops *before* choosing at the reset menu.
private def win := play state10 (route ++ rest)
  30147259507265859712549577746245824578371129356320777461161916860316254208
private def retry (w : State) := play w route
  6814839988256261685312411980599052925355909293358697576648129729823976194048

private def witness := win.any fun w =>
  w.cursor.isNone && w.regs.read ⟨.g,23⟩ == 1 && w.regs.read ⟨.g,1010⟩ == 64 &&
  (retry w).any fun m => m.cursor == some ⟨2511,254⟩ &&
    (transition program m .interrupt).any fun t => t.cursor.isNone &&
      t.regs.read ⟨.g,23⟩ == 0 && t.regs.read ⟨.g,1010⟩ == 64 && t.regs.read ⟨.g,118⟩ == 1

private theorem verified : witness = true := by decide +kernel

theorem separation : ∃ w m t : State,
    Reachable program {} w ∧ w.cursor = none ∧ w.regs.read ⟨.g,23⟩ = 1 ∧
    w.regs.read ⟨.g,1010⟩ = 64 ∧ Reachable program w m ∧ m.cursor = some ⟨2511,254⟩ ∧
    transition program m .interrupt = some t ∧ t.cursor = none ∧
    t.regs.read ⟨.g,23⟩ = 0 ∧ t.regs.read ⟨.g,1010⟩ = 64 ∧ t.regs.read ⟨.g,118⟩ = 1 := by
  have h := verified
  unfold witness at h
  cases a : win with
  | none => simp [a] at h
  | some w =>
    cases b : retry w with
    | none => simp [a,b] at h
    | some m =>
      cases c : transition program m .interrupt with
      | none => simp [a,b,c] at h
      | some t =>
        simp [a,b,c] at h
        obtain ⟨_,r,_⟩ := school_run
        have d := dense
        simp only [List.all_append,Bool.and_eq_true] at d
        exact ⟨w,m,t,GlobalInvariants.reachableTrans (replay_sound r) (play_sound dense a),
          h.1.1.1,h.1.1.2,h.1.2,play_sound d.1 b,h.2.1,c,h.2.2.1.1.1,h.2.2.1.1.2,
          h.2.2.1.2,h.2.2.2⟩

end
end Clannad.ComboRecords
