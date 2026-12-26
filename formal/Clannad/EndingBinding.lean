import Clannad.Presentation
import Clannad.Certificate

namespace Clannad.Ending.Binding
open Generated

private def stableSlot (r : Slot) := r.bank == .f && r.index != 1112

/-- The common ending may change scratch registers but never the ending
signature. Every uninterrupted presentation exits through the same PC. -/
private def safe (pc : Nat) : Op → Bool
  | .returnmenu => pc == 76
  | .set r _ => !stableSlot r && pc < 76
  | .nar _ | .event _ => pc < 76
  | .test _ alt => pc < 76 && alt ≤ 76
  | .go alt => alt ≤ 76
  | _ => false

private theorem checked : (List.range 77).all (fun pc =>
    (scene444.stream.fetch pc).any fun i => safe pc i.op) = true := by decide +kernel

private theorem finish {s : State} {xs : List Instr} (play : Presentation program s xs)
    {pc : Nat} (cur : s.cursor = some ⟨444,pc⟩) (bound : pc ≤ 76) :
    ∃ t n, replay program s (List.replicate n .advance) = some t ∧ t.cursor = some ⟨444,76⟩ ∧
      transition program t .advance = some (title program t) ∧
      ∀ k, stableSlot k = true → s.regs.read k = t.regs.read k := by
  induction play generalizing pc
  case title h => simp [h] at cur
  case showStep s c i t tail atC ins step _ ih =>
    cases Option.some.inj (atC.symm.trans cur)
    have ok := List.all_eq_true.mp checked pc (List.mem_range.mpr (Nat.lt_succ_of_le bound))
    rw [show scene444.stream.fetch pc = some i from (view444.lookup pc).symm.trans ins] at ok
    have exec := step
    simp only [transition,cur,ins,Option.bind_eq_bind,Option.bind] at exec
    cases op : i.op <;> simp [op,safe] at ok
    case returnmenu => exact ⟨s,0,rfl,ok ▸ cur,by simp [transition,cur,ins,op,execute],fun _ _ => rfl⟩
    all_goals simp only [op,execute,Option.pure_def,Option.some.injEq] at exec
    case' test => split at exec
    all_goals subst t
    all_goals obtain ⟨u,n,path,last,ret,keep⟩ := ih rfl (by omega)
    all_goals refine ⟨u,n+1,by simp [List.replicate_succ,replay,step,path],last,ret,?_⟩
    all_goals try exact keep
    intro k hk
    rename_i dst value _
    have ne : k ≠ dst := fun eq => by rw [eq,ok.1] at hk; contradiction
    simpa [Store.read_write,ne] using keep k hk

abbrev Scope := Option (Expr × Bool)

def expected (gate : Expr) (route : Scope) : Observation :=
  let e := match route with
    | none => gate
    | some (r,b) => Expr.bin .and (.bin .ne gate (.lit 0))
        (.bin (if b then .ne else .eq) r (.lit 0))
  ⟨⟨444,76⟩,some .advance,none,some (e,true),0⟩

/-- Check the actual terminal observation against every integer point
of the ending polytope. The chapter restriction remains independent. -/
def check (o : Observation) (route : Scope) (gate : Expr) (xs : List Instr) (cue : Instr) :=
  o == expected gate route && route.all (readsOnly stableSlot ·.1) && observedExpr gate && readsOnly stableSlot gate &&
  xs.contains cue && models.all fun m =>
    (render scene444.stream m 0 100).any fun ys => (gate.eval m != 0) == (ys == xs)

private theorem classify {s : State} {xs : List Instr} {gate : Expr}
    (start : s.cursor = some ⟨444,0⟩) (legal : seven (signature s.regs) = true)
    (reads : observedExpr gate = true)
    (rows : models.all (fun m =>
      (render scene444.stream m 0 100).any fun ys => (gate.eval m != 0) == (ys == xs)) = true) :
    ∃ ys, Presentation program s ys ∧ ((gate.eval s.regs != 0) = true ↔ ys = xs) := by
  obtain ⟨m,mem,eq⟩ := List.mem_map.mp ((models_iff _).mpr legal)
  have ag : agrees s.regs m := by
    intro k hk
    rw [List.map_inj_left.mp eq k hk]
    exact (read_sig (List.all_eq_true.mp (show flags.all relevant = true by decide) k hk)).symm
  have row := List.all_eq_true.mp rows m mem
  cases result : render scene444.stream m 0 100 with
  | none => simp [result] at row
  | some ys =>
    refine ⟨ys,render_sound view444.lookup start ag result,?_⟩
    rw [eval_eq_on_reads (allow := fun k => flags.contains k) (t := m) (fun k h => ag k (List.contains_iff_mem.mp h)) reads]
    simp [result] at row
    rw [row,beq_iff_eq]

def Correct (s : State) (o : Observation) (route : Scope) (xs : List Instr) (cue : Instr) :=
  ∃ t n, replay program s (List.replicate n .advance) = some t ∧ t.cursor = some ⟨444,76⟩ ∧
    transition program t .advance = some (title program t) ∧ cue ∈ xs ∧
    (o.matches t .advance = true ↔ Presentation program s xs ∧
      route.all (fun (e,b) => (e.eval s.regs != 0) == b) = true)

theorem check_sound {s : State} {xs : List Instr} {gate : Expr} {cue : Instr}
    {o : Observation} {route : Scope} (ok : check o route gate xs cue = true)
    (start : s.cursor = some ⟨444,0⟩) (legal : seven (signature s.regs) = true) :
    Correct s o route xs cue := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨rfl,ctx⟩,reads⟩,stable⟩,mem⟩,rows⟩ := ok
  obtain ⟨ys,play,iff⟩ := classify start legal reads rows
  obtain ⟨t,n,path,last,ret,keep⟩ := finish play start (by decide)
  refine ⟨t,n,path,last,ret,mem,?_⟩
  have exactPlay : Presentation program s xs ↔ ys = xs := ⟨play.unique,fun h => h ▸ play⟩
  rw [exactPlay,← iff]
  have eq := eval_eq_on_reads keep stable
  cases route with
  | none => simp [expected,Observation.matches,last,eq]
  | some pair =>
    obtain ⟨r,b⟩ := pair
    have er := eval_eq_on_reads (e := r) keep ctx
    cases b <;> simp [expected,Observation.matches,last,eq,er,Expr.eval,truth]

end Clannad.Ending.Binding
