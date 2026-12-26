import Clannad.FreshFlag
import Clannad.Verify

namespace Clannad.Verify.HiddenDispatch

/-! Exact effects up to the common continuation, gamebook restart or
return, or next scene. The log is newest first, so tests can consult the
last write without assuming anything about the incoming store. -/

abbrev Writes := List (Slot × Int)

def applyWrites (r : Store) : Writes → Store
  | [] => r
  | (k,n)::xs => (applyWrites r xs).write k n

private theorem known {xs : Writes} {k : Slot} {v : Int} (h : xs.lookup k = some v)
    (r : Store) : (applyWrites r xs).read k = v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨j,n⟩ := x
    by_cases e : k = j
    · subst j; simp [List.lookup] at h; simp [applyWrites,Store.read_write,h]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr e] at h
      simp [applyWrites,Store.read_write,e,ih h]

structure Route where
  start : Cursor
  dest : Option Cursor
  extra : Bool → Writes

private def answer : Slot := ⟨.f,1089⟩
private def mark (i : Nat) : Slot × Int := (⟨.f,i⟩,1)

def routes : List Route := [
  ⟨⟨425,606⟩,some ⟨425,567⟩,fun b => if b then [mark 843] else []⟩,
  ⟨⟨425,638⟩,some ⟨425,567⟩,fun _ => []⟩,
  ⟨⟨4418,242⟩,some ⟨4418,276⟩,fun b => if b then [mark 407,mark 406] else []⟩,
  ⟨⟨4418,270⟩,some ⟨4418,276⟩,fun b => if b then [] else [mark 406]⟩,
  ⟨⟨555,146⟩,none,fun _ => []⟩,
  ⟨⟨6428,1398⟩,some ⟨6429,0⟩,fun b => (⟨.f,1118⟩,0)::(if b then [mark 26] else [])⟩]

def destination (r : Route) (b : Bool) :=
  if r.dest.isNone && !b then some (Cursor.mk 555 5) else r.dest

def result (p : Program) (s : State) (dest : Option Cursor) (xs : Writes) : State :=
  let u := {s with regs := applyWrites s.regs xs}
  match dest with
  | some c => {u with cursor := some c}
  | none => match s.stack with
    | [] => title p u
    | d::ds => {u with cursor := some d, stack := ds}

private def walk (p : Program) (dest : Option Cursor) (expected : Writes) :
    Nat → Cursor → Writes → Bool
  | 0, _, _ => false
  | fuel+1, c, xs =>
    if dest == some c then decide (xs = expected) else
    let go := walk p dest expected fuel
    let next := {c with pc := c.pc+1}
    match (p.fetch c).map Instr.op with
    | some (.test (.bin .eq (.read k) (.lit n)) j) =>
      (xs.lookup k).any fun v => go (if v == n then next else {c with pc := j}) xs
    | some (.go j) => go {c with pc := j} xs
    | some (.jump sc j) => go ⟨sc,j⟩ xs
    | some (.set k (.lit n)) => go next ((k,n)::xs)
    | some (.nar _) | some (.event _) => go next xs
    | some .ret => dest.isNone && decide (xs = expected)
    | _ => false

private theorem walk_sound {p : Program} {dest : Option Cursor} {xs expected : Writes}
    {fuel : Nat} {c : Cursor} (ok : walk p dest expected fuel c xs = true) (s : State) :
    ∃ n, replay p {s with cursor := some c, regs := applyWrites s.regs xs}
      (List.replicate n .advance) = some (result p s dest expected) := by
  induction fuel generalizing c xs with
  | zero => contradiction
  | succ fuel ih =>
    simp only [walk] at ok
    split at ok
    · rename_i stop
      simp at ok stop
      subst xs dest
      exact ⟨0,rfl⟩
    split at ok <;> try contradiction
    all_goals rename_i op
    all_goals obtain ⟨i,f,eq⟩ := Option.map_eq_some.mp op
    case _ =>
      rename_i k n j
      cases h : xs.lookup k <;> simp [h] at ok
      obtain ⟨m,run⟩ := ih ok
      refine ⟨m+1,?_⟩
      simp only [List.replicate_succ,replay,transition,f,Option.bind_eq_bind,Option.some_bind,
        eq,execute,Expr.eval,known h,truth,Option.pure_def]
      split <;> simp_all
    all_goals try
      obtain ⟨m,run⟩ := ih ok
      exact ⟨m+1,by simpa only [List.replicate_succ,replay,transition,f,Option.bind_eq_bind,
        Option.some_bind,eq,execute,Expr.eval,applyWrites,Option.pure_def] using run⟩
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨1,?_⟩
    cases h : s.stack <;> simp [replay,transition,f,eq,execute,h,result,title]

def writes (r : Route) (b : Bool) : Writes :=
  r.extra b ++ [(answer,(b.toNat : Int))]

private def checkRoute (p : Program) (r : Route) :=
  match (p.fetch r.start).map Instr.op with
  | some (.menu k os) => k == answer && os.size == 2 && [true,false].all fun b =>
      walk p (destination r b) (writes r b) 96 {r.start with pc := r.start.pc+1}
        [(answer,(b.toNat : Int))]
  | _ => false

/-- The earlier writer skips the strategy prompt. After either write
the remaining scenes and all suspended helpers stay past the prompt. -/
private def strategy : FreshFlag where
  index := 26
  writer c := c.scene == 6428 && (c.pc == 1387 || c.pc == 1416)
  terminal c :=
    let sc := c.scene
    (sc == 6428 && ((1388 ≤ c.pc && c.pc ≤ 1390) || 1417 ≤ c.pc)) ||
    sc == 444 || (1426 ≤ sc && sc ≤ 1518) || (6429 ≤ sc && sc ≤ 6514) || sc == 7300
  helper sc := [1006,1008,1009,6900,9035,9054,9070,9074,9079,9600,9999].contains sc
  jumps := true


private def caller : Cursor := ⟨420,127⟩

private def bookOp (sc pc : Nat) : Op → Bool
  | .call target _ => sc != 555 && (target != 555 || (Cursor.mk sc (pc+1)) == caller)
  | .jump target _ => target != 555
  | _ => true

private def bookCheck (p : Program) :=
  p.entries.all (·.scene != 555) &&
  GlobalInvariants.checkProgramAt p (fun sc pc i => bookOp sc pc i.op) (fun _ _ _ => true)

private def Framed (s : State) :=
  (∀ d ∈ s.stack, d.scene ≠ 555) ∧
  (∀ d, s.cursor = some d → d.scene = 555 → s.stack.head? = some caller)

private theorem frame {p : Program} (ok : bookCheck p = true)
    (s t : State) (step : Step p s t) (inv : Framed s) : Framed t := by
  obtain ⟨a,run⟩ := step
  obtain ⟨entries,scan⟩ := Bool.and_eq_true_iff.mp ok
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at run
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at run
    split at run <;> cases run
    have ne := Array.all_eq_true_iff_forall_mem.mp entries _ (Array.mem_of_getElem? e)
    simp [Framed,bne_iff_ne.mp ne]
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at run
    rename_i i
    have law := GlobalInvariants.checkProgramAt_sound scan (fun _ _ _ _ _ _ _ _ _ => rfl) f
    have here := inv.2 c pos
    have back := inv.1
    revert law
    apply execute_cases (motive := fun o _ u => bookOp c.scene c.pc o = true → Framed u) run <;> intros
    all_goals try exact ⟨back,by simp; exact here⟩
    all_goals try solve | simp [Framed,title]
    all_goals rename_i h
    all_goals simp [bookOp] at h
    · split <;> exact ⟨back,by simp; exact here⟩
    · simp [Framed,back,h]; exact back
    · simp [Framed,back,h.1]
      exact ⟨back,fun eq => h.2.resolve_left (fun ne => ne eq)⟩
    · split
      · simp [Framed,title]
      · rename_i d ds eq
        rw [eq] at back
        simp at back
        simp [Framed,back]; exact back.2
def check (p : Program) := strategy.check p && bookCheck p && routes.all (checkRoute p)

/-- For either input the whole state at the join is determined, including
the return stack, syscom, names and every unrelated register. -/
theorem check_sound {p : Program} (ok : check p = true) {r : Route} (mem : r ∈ routes)
    {s : State} (pos : s.cursor = some r.start) (b : Bool) :
    ∃ n, replay p s (.choose b.toNat :: List.replicate n .advance) =
      some (result p s (destination r b) (writes r b)) := by
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r mem
  unfold checkRoute at pass
  split at pass <;> try contradiction
  rename_i k os op
  obtain ⟨i,f,eq⟩ := Option.map_eq_some.mp op
  simp only [Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨rfl,size⟩,go⟩ := pass
  obtain ⟨n,run⟩ := walk_sound (List.all_eq_true.mp go b (by cases b <;> simp)) s
  have lt : b.toNat < os.size := by cases b <;> simp [size]
  exact ⟨n,by simpa [replay,transition,pos,f,eq,execute,guard,lt,applyWrites] using run⟩

theorem strategy_sound {p : Program} {names : NameMode} {s : State} (ok : check p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨6428,1398⟩) (b : Bool) :
    ∃ n t, replay p s (.choose b.toNat :: List.replicate n .advance) = some t ∧
      t.cursor = some ⟨6429,0⟩ ∧ t.regs.read ⟨.f,26⟩ = b.toNat := by
  have zero := strategy.zero (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    reach pos (by decide) (by decide)
  change s.regs.read ⟨.f,26⟩ = 0 at zero
  obtain ⟨n,run⟩ := check_sound (r := routes[5]) ok (by exact List.getElem_mem _) pos b
  refine ⟨n,_,run,rfl,?_⟩
  cases b <;> simp [routes,result,writes,applyWrites,destination,answer,mark,Store.read_write,zero]

theorem book_sound {p : Program} {names : NameMode} {s : State} (ok : check p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨555,146⟩) (b : Bool) :
    ∃ n t, replay p s (.choose b.toNat :: List.replicate n .advance) = some t ∧
      t.cursor = some (if b then ⟨420,127⟩ else ⟨555,5⟩) ∧
      t.stack = (if b then s.stack.tail else s.stack) := by
  have inv := reach.invariant (frame (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)
    (by simp [Framed])
  have head := inv.2 _ pos rfl
  obtain ⟨n,run⟩ := check_sound (r := routes[4]) ok (by exact List.getElem_mem _) pos b
  refine ⟨n,_,run,?_⟩
  cases h : s.stack <;> simp [h] at head
  cases b <;> simp [routes,result,destination,h,head,caller]

end Clannad.Verify.HiddenDispatch
