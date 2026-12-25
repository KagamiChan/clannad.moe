import Clannad.EntryReplay
import Clannad.EndingFlow

namespace Clannad.EntryBound.NameReplay
open Generated Generated.EntryWitness Ending

/-- Name tests use local scratch registers. A later ordinary assignment
to the first register kills its taint before the final dialog test. -/
def first : Slot := ⟨.f,1090⟩
def clean (dirty : Bool) (k : Slot) : Bool :=
  !(k.bank == .f && ((dirty && k == first) || (1091 ≤ k.index && k.index ≤ 1096)))

def globals (r : Store) : Store := r.filter (·.1.bank == .g)

structure Agree (b : Bool) (r t : Store) : Prop where
  live : ∀ k, clean b k = true → r.read k = t.read k
  persistent : globals r = globals t

theorem same (b : Bool) (r : Store) : Agree b r r := ⟨fun _ _ => rfl,rfl⟩

private theorem globals_write (s : Store) (k : Slot) (x : Int) :
    globals (s.write k x) = if k.bank == .g then (globals s).write k x else globals s := by
  cases keep : k.bank == .g <;> by_cases zero : x = 0 <;>
    simp [globals,Store.write,zero,keep,List.filter_filter,List.filter_cons,Bool.and_comm]
  all_goals apply List.filter_congr
            intro p hp
            by_cases e : p.1 = k <;> simp [e,keep]

private theorem Agree.write {b r t} (h : Agree b r t) (k : Slot) (x : Int) :
    Agree (b && k != first) (r.write k x) (t.write k x) := by
  constructor
  · intro j hj
    rw [Store.read_write,Store.read_write]
    split
    · rfl
    · apply h.live
      by_cases e : k = first
      · subst k; simp_all [clean]
      · simpa [show (k != first) = true from bne_iff_ne.mpr e] using hj
  · simp only [globals_write,h.persistent]

private theorem Agree.hide {b r t} (h : Agree b r t) : Agree true r t := by
  refine ⟨fun k hk => h.live k ?_, h.persistent⟩
  cases b <;> simp_all [clean]
  exact hk.imp_right And.right

private theorem Agree.scratch {r t} (h : Agree true r t) (k : Slot) (v : Int)
    (hidden : clean true k = false) : Agree true r (t.write k v) := by
  constructor
  · intro j hj
    rw [Store.read_write, if_neg (show j ≠ k by intro e; subst j; simp_all),h.live _ hj]
  · have bank : k.bank = .f := by simp [clean] at hidden; exact hidden.1
    simp [globals_write,bank,h.persistent]

/-- Every path in a certified interval advances towards the join and
can change only scratch values. This is an existential replay lemma,
so enabled narration interrupts need not be taken. -/
def silent (stop pc : Nat) : Op → Bool
  | .nar _ => true
  | .nameCheck k .. => !clean true k
  | .test _ q | .go q => pc < q && q ≤ stop
  | _ => false

private def scan (code : Code) (stop : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 => (code.fetch pc).any (fun i => silent stop pc i.op) && scan code stop (pc+1) n

def cone (code : Code) (stop pc : Nat) := scan code stop pc (stop-pc)

private theorem cone_at {code stop pc} (ok : cone code stop pc = true) {q : Nat}
    (lo : pc ≤ q) (hi : q < stop) : ∃ i, code.fetch q = some i ∧ silent stop q i.op = true := by
  unfold cone at ok
  generalize e : stop - pc = n at ok
  induction n generalizing pc with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · cases f : code.fetch pc <;> simp [f] at ok
      exact ⟨_,rfl,ok.1⟩
    · exact ih lt (by omega) ok.2

def atPC (s : State) (id q : Nat) : State := {s with cursor := some ⟨id,q⟩}

def Valid (n : NameMode) := n = .steamDefault ∨
  ∃ i bits, n = .custom i ∧ program.nameProfiles[i]? = some bits

private theorem silent_step (v : SceneView program) (s : State) (valid : Valid s.names) {base} (agree : Agree true base s.regs)
    {pc stop} (lt : pc < stop) {i : Instr} (f : v.code.fetch pc = some i)
    (ok : silent stop pc i.op = true) :
    ∃ q r, pc < q ∧ q ≤ stop ∧ Agree true base r ∧
      transition program (atPC s v.id pc) .advance = some {atPC s v.id q with regs := r} := by
  simp only [transition,atPC,v.lookup,f,Option.bind_eq_bind,Option.some_bind]
  cases op : i.op <;> simp [op,silent] at ok
  case test e q =>
    simp only [execute,Option.pure_def]
    split
    · exact ⟨_,_,Nat.lt_succ_self pc,lt,agree,rfl⟩
    · exact ⟨_,_,ok.1,ok.2,agree,rfl⟩
  case go => exact ⟨_,_,ok.1,ok.2,agree,rfl⟩
  case nar => exact ⟨pc+1,_,Nat.lt_succ_self _,lt,agree,rfl⟩
  case nameCheck k j d =>
    rcases valid with h | ⟨idx,bits,h,read⟩
    · exact ⟨pc+1,_,Nat.lt_succ_self _,lt,agree.scratch k (truth d) ok,by simp [execute,h]⟩
    · exact ⟨pc+1,_,Nat.lt_succ_self _,lt,agree.scratch k (truth (bits.testBit j)) ok,
        by simp [execute,h,read]⟩

private theorem join (v : SceneView program) {lo stop pc : Nat}
    (ok : cone v.code stop lo = true) (lower : lo ≤ pc) (upper : pc ≤ stop)
    (s : State) (valid : Valid s.names) {base} (agree : Agree true base s.regs) :
    ∃ r, Agree true base r ∧ Paid (atPC s v.id pc) {atPC s v.id stop with regs := r} 0 := by
  by_cases done : pc = stop
  · subst pc
    exact ⟨_,agree,[],rfl,rfl⟩
  have lt : pc < stop := by omega
  obtain ⟨i,f,good⟩ := cone_at ok lower lt
  obtain ⟨q,r,more,room,h,ex⟩ := silent_step v s valid agree lt f good
  obtain ⟨t,ht,run⟩ := join v ok (Nat.le_trans lower (Nat.le_of_lt more)) room {s with regs := r} valid h
  have one : Paid (atPC s v.id pc) {atPC s v.id q with regs := r} 0 :=
    ⟨[.advance],by simp [replay,ex],rfl⟩
  exact ⟨_,ht,one.trans run⟩
termination_by stop - pc

def safe (b : Bool) : Op → Bool
  | .test e _ | .set _ e => readsOnly (clean b) e
  | .nameCheck .. => false
  | _ => true

def after (b : Bool) : Op → Bool
  | .set k _ | .menu k _ | .dialog k => b && k != first
  | _ => b

def actual (s : State) (n : NameMode) (r : Store) : State := {s with regs := r, names := n}

private theorem ordinary {s : State} {r b} (n : NameMode) (h : Agree b s.regs r)
    {c : Cursor} {op a t} (ok : safe b op = true) (ex : execute program s c op a = some t) :
    ∃ u, Agree (after b op) t.regs u ∧ (t.cursor = none → t.regs = u) ∧ execute program (actual s n r) c op a = some (actual t n u) := by
  have pers := h.persistent
  unfold globals at pers
  revert ok
  apply execute_cases ex
  · intro k e he
    have eq := eval_eq_on_reads h.live he
    exact ⟨_,h.write k (e.eval s.regs),by simp,by simp [actual,execute,eq]⟩
  · intro e pc he
    have eq := eval_eq_on_reads h.live he
    split <;> exact ⟨_,h,by simp,by simp_all [actual,execute]⟩
  · intro _ _; exact ⟨_,h,by simp,rfl⟩
  · intro _ _ _; exact ⟨_,h,by simp,rfl⟩
  · intro _ _ _; exact ⟨_,h,by simp,rfl⟩
  · intro _
    cases hs : s.stack with
    | nil => exact ⟨_,same ..,fun _ => rfl,by simp [execute,actual,hs,title,pers]⟩
    | cons => exact ⟨_,h,by simp,by simp [actual,execute,hs]⟩
  · intro _; exact ⟨_,same ..,fun _ => rfl,by simp [execute,actual,title,pers]⟩
  · intro _ en _; exact ⟨_,same ..,fun _ => rfl,by simp [execute,actual,title,pers,en,guard]⟩
  · intro _ _ en _
    exact ⟨_,same ..,fun _ => rfl,by simp [execute,actual,title,pers,en,guard]⟩
  · intro k opts j hj _
    exact ⟨_,h.write k j,by simp,by simp [actual,execute,hj,guard]⟩
  · intro _ _; exact ⟨_,h,by simp,rfl⟩
  · intro _ _; exact ⟨_,h,by simp,rfl⟩
  · intro _ _; exact ⟨_,h,by simp,rfl⟩
  · intro k y _; exact ⟨_,h.write k (truth y),by simp,rfl⟩
  · intros; contradiction

/-- Hints identify a join and the number of default tokens it replaces.
Only the cone proof and subsequent successful replay matter for soundness. -/
def spans : List (Cursor × Nat × Nat) :=
  [(⟨6502,333⟩,342,6),(⟨2417,155⟩,167,4),(⟨5418,114⟩,128,10),(⟨5428,222⟩,228,4),
   (⟨6416,362⟩,435,27),(⟨6417,730⟩,765,19),(⟨6419,300⟩,325,16),(⟨6419,368⟩,376,5)]

structure Machine where
  s : State
  dirty : Bool := false
  skip : Nat := 0

def atom (v : SceneView program) (m : Machine) (a : Action) : Option Machine := do
  if m.skip > 0 then return {m with skip := m.skip-1}
  let c ← m.s.cursor
  guard (c.scene == v.id)
  let i ← v.code.fetch c.pc
  if safe m.dirty i.op then
    let t ← execute program m.s c i.op a
    return {s := t, dirty := after m.dirty i.op}
  let (stop,count) ← spans.lookup c
  guard (c.pc ≤ stop && cone v.code stop c.pc)
  return ⟨atPC m.s v.id stop,true,count-1⟩

def Refines (m : Machine) (n : NameMode) (t : State) :=
  ∃ r, Agree m.dirty m.s.regs r ∧ (m.s.cursor = none → m.s.regs = r) ∧ t = actual m.s n r

def Sim (m z : Machine) :=
  ∀ n, Valid n → ∀ t, Refines m n t → ∃ u, Paid t u 0 ∧ Refines z n u

theorem Sim.refl {m z : Machine} (eq : m.s = z.s) (b : m.dirty = z.dirty) : Sim m z := by
  rintro n _ t h
  exact ⟨t,⟨[],rfl,rfl⟩,by simpa [Refines,eq,b] using h⟩

theorem Sim.trans {m z w} (h : Sim m z) (g : Sim z w) : Sim m w := by
  intro n ok t ht
  obtain ⟨u,x,y⟩ := h n ok t ht
  obtain ⟨v,j,k⟩ := g n ok u y
  exact ⟨v,x.trans j,k⟩

theorem atom_sound {v m a z} (ok : atom v m a = some z) : Sim m z := by
  unfold atom at ok
  split at ok
  · cases ok; exact Sim.refl rfl rfl
  cases cur : m.s.cursor with
  | none => simp [cur] at ok
  | some c =>
    obtain ⟨id,pc⟩ := c
    by_cases eq : id = v.id
    · subst id
      cases f : v.code.fetch pc with
      | none => simp [cur,guard,f] at ok
      | some i =>
        simp only [cur,Option.bind_eq_bind,Option.some_bind,guard,beq_self_eq_true,
          ↓reduceIte,Option.pure_def,f] at ok
        split at ok
        · rename_i safeOp
          cases ex : execute program m.s ⟨v.id,pc⟩ i.op a with
          | none => simp [ex] at ok
          | some t =>
            simp [ex] at ok
            subst z
            rintro n _ _ ⟨r,h,_,rfl⟩
            obtain ⟨u,hu,eq,move⟩ := ordinary n h safeOp ex
            have step : transition program (actual m.s n r) a = some (actual t n u) := by
              simp only [transition,actual,cur,v.lookup,f,Option.bind_eq_bind,Option.some_bind]
              exact move
            have no : entry a = false := by
              cases a <;> try rfl
              cases op : i.op <;> simp [op,execute] at ex
            exact ⟨_,⟨[a],by simp [replay,step],by simp [List.countP_cons,no]⟩,u,hu,eq,rfl⟩
        · cases l : spans.lookup ⟨v.id,pc⟩ with
          | none => simp [l] at ok
          | some pair =>
            obtain ⟨stop,count⟩ := pair
            by_cases good : pc ≤ stop ∧ cone v.code stop pc = true
            · simp [l,guard,good] at ok
              subst z
              rintro n valid _ ⟨r,h,_,rfl⟩
              obtain ⟨t,ht,run⟩ := join v good.2 (Nat.le_refl pc) good.1 (actual m.s n r) valid h.hide
              have init : atPC (actual m.s n r) v.id pc = actual m.s n r := by simp [actual,atPC,← cur]
              rw [init] at run
              exact ⟨_,run,t,ht,by simp [atPC],rfl⟩
            · simp [l,guard,good] at ok; contradiction
    · simp [cur,guard,eq] at ok
      contradiction

def many {α : Type} (f : Machine → α → Option Machine) : Machine → List α → Option Machine
  | m, [] => some m
  | m, a :: as => (f m a).bind (fun z => many f z as)

private theorem many_sound {α : Type} {f : Machine → α → Option Machine}
    (step : ∀ {m a z}, f m a = some z → Sim m z)
    {m as z} (ok : many f m as = some z) : Sim m z := by
  induction as generalizing m with
  | nil => cases ok; exact Sim.refl rfl rfl
  | cons a as ih =>
    cases ex : f m a with
    | none => simp [many,ex] at ok
    | some u => exact (step ex).trans (ih (by simpa [many,ex] using ok : many f u as = some z))

def token (v : SceneView program) (m : Machine) : BatchAction → Option Machine
  | .act a => atom v m a
  | .advances n => many (atom v) m (List.replicate n .advance)
  | .narration n => do
    let c ← m.s.cursor
    guard (c.scene == v.id && n - m.skip ≤ v.code.narrations c.pc)
    return {m with s := m.s.afterNarrations c (n-m.skip), skip := m.skip-n}

private theorem token_sound {v m a z} (ok : token v m a = some z) : Sim m z := by
  cases a with
  | act => exact atom_sound ok
  | advances => exact many_sound atom_sound ok
  | narration n =>
    cases cur : m.s.cursor with
    | none => simp [token,cur] at ok
    | some c =>
      obtain ⟨id,pc⟩ := c
      by_cases good : id = v.id ∧ n - m.skip ≤ v.code.narrations pc
      · obtain ⟨rfl,room⟩ := good
        simp [token,cur,guard,room] at ok
        subst z
        rintro names _ _ ⟨r,h,_,rfl⟩
        have c : (actual m.s names r).cursor = some ⟨v.id,pc⟩ := cur
        exact ⟨_,⟨_,narration_steps v.lookup c room,by simp [List.countP_replicate,entry]⟩,r,h,by simp [State.afterNarrations],rfl⟩
      · simp [token,cur,guard,good] at ok; contradiction

def block (m : Machine) : Block program → Option Machine
  | .single _ => none
  | .scene v bs => many (token v) m bs

private theorem block_sound {m a z} (ok : block m a = some z) : Sim m z := by
  cases a with
  | single => contradiction
  | scene => exact many_sound token_sound ok

/-- A leg starts with one title entry. Only the globally persistent store
is passed across the next title boundary. -/
def leg (s t : State) : List (Block program) → Bool
  | .single (.enter i) :: bs =>
    s.cursor.isNone && ((transition program s (.enter i)).bind fun u =>
      many block {s := u} bs).any fun m =>
        m.s.cursor.isNone && m.s == t
  | _ => false

def school : List (List (Block program) × State) :=
  [(leg0,state1), (leg1,state2), (leg2,state3), (leg3,state4),
   (leg4,state5), (leg5,state6), (leg6,state7), (leg7,state8), (leg8,state9),(leg9,state10)]
def winter : List (List (Block program) × State) :=
  [(leg10,state11), (leg11,state12), (leg12,state13)]

def chain (s t : State) : List (List (Block program) × State) → Bool
  | [] => s == t
  | (bs,u) :: rest => leg s u bs && chain u t rest

set_option maxRecDepth 100000

-- Check one leg per kernel reduction to bound the live reduction cache.
set_option maxHeartbeats 2000000 in
theorem school_ok : chain {} state10 school = true := by
  simp only [school,chain,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1000000 in
theorem winter_ok : chain state10 state13 winter = true := by
  simp only [winter,chain,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem enter {s u : State} {i : Nat} (cur : s.cursor = none)
    (go : transition program s (.enter i) = some u) (n : NameMode) :
    transition program {s with names := n} (.enter i) = some {u with names := n} := by
  cases f : program.entries[i]? with
  | none => simp [transition,cur,enterTitle,f] at go
  | some e =>
    by_cases h : e.guard.eval s.regs ≠ 0
    · simp [transition,cur,enterTitle,f,guard,h] at go
      subst u
      simp [transition,cur,enterTitle,f,guard,h]
    · simp [transition,cur,enterTitle,f,guard,show e.guard.eval s.regs = 0 by omega] at go; contradiction

theorem leg_sound {s t bs} (ok : leg s t bs = true) {n} (valid : Valid n) :
    Paid {s with names := n} {t with names := n} 1 := by
  match bs with
  | .single (.enter i) :: rest =>
    cases go : transition program s (.enter i) with
    | none => simp [leg,go] at ok
    | some u =>
      cases run : many block {s := u} rest with
      | none => simp [leg,go,run] at ok
      | some z =>
        simp only [leg,go,Option.bind_eq_bind,Option.some_bind,run,Option.any_some,Bool.and_eq_true,
          Option.isNone_iff_eq_none,beq_iff_eq] at ok
        obtain ⟨cur,fin,rfl⟩ := ok
        have one : Paid {s with names := n} {u with names := n} 1 :=
          ⟨[.enter i], by simp [replay,enter cur go n],rfl⟩
        obtain ⟨_,zero,r,h,eq,rfl⟩ := many_sound block_sound run n valid {u with names := n}
          ⟨_,same ..,fun _ => rfl,rfl⟩
        rw [← eq fin] at zero
        exact one.trans zero
  | [] => contradiction
  | .single .advance :: _ | .single .interrupt :: _ | .single (.answer _) :: _ | .single (.choose _) :: _ => contradiction
  | .scene .. :: rest => contradiction

theorem chain_sound {s t legs} (ok : chain s t legs = true) {n} (valid : Valid n) :
    Paid {s with names := n} {t with names := n} legs.length := by
  induction legs generalizing s with
  | nil =>
    simp [chain] at ok
    subst s
    exact ⟨[],rfl,rfl⟩
  | cons pair rest ih =>
    obtain ⟨bs,u⟩ := pair
    simp only [chain,Bool.and_eq_true] at ok
    simpa only [List.length_cons,Nat.add_comm 1] using
      (leg_sound ok.1 valid).trans (ih ok.2)

end Clannad.EntryBound.NameReplay
