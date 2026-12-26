import Clannad.MenuPath
import Clannad.HiddenDispatch
import Clannad.Verify.GuidanceDispatch
import Clannad.ReadFlow

namespace Clannad.Verify.HiddenOutcome

private def f := Slot.mk .f
private def g := Slot.mk .g

/-- The two shot flags are fresh on every approach. After a writer, the
remaining arm and its continuation cannot enter another shot menu. -/
private def shotFlag (k : Nat) : FreshFlag where
  index := k
  writer c := c.scene == 6430
  terminal c :=
    let sc := c.scene
    (sc == 6430 && [(546,602),(691,691),(804,860),(942,943),(1079,1135),
      (1251,1251),(1476,1538),(1608,1608),(1762,2343)].any fun (l,h) => l ≤ c.pc && c.pc ≤ h) ||
    sc == 444 || (1426 ≤ sc && sc ≤ 1518) || (6444 ≤ sc && sc ≤ 6514) || sc == 7300
  helper sc := [1006,1008,1009,6900,9035,9054,9070,9074,9079,9600,9999].contains sc
  jumps := true

def shots : List Nat := [541,799,1074,1471,1757]

private def goal (b : Bool) : GuidanceDispatch.Goal :=
  {dst := {cursor := ⟨if b then 6501 else 6445,0⟩}, avoid := some ⟨if b then 6445 else 6501,0⟩}

def partner (p : Program) :=
  (shotFlag 836).check p && (shotFlag 837).check p &&
  shots.all fun pc => [false,true].all fun b =>
    GuidanceDispatch.check p ⟨6430,pc⟩ (some b.toNat) [(f 836,0),(f 837,0)] [] (goal b)

theorem partner_sound {p : Program} {s : State} {names : NameMode} {pc : Nat} (ok : partner p)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨6430,pc⟩) (mem : pc ∈ shots) (b : Bool) :
    ∃ t, transition p s (.choose b.toNat) = some t ∧ GuidanceDispatch.Arrives p (goal b) t := by
  simp only [partner,Bool.and_eq_true] at ok
  obtain ⟨⟨a,d⟩,all⟩ := ok
  have early (i : Nat) : (shotFlag i).terminal ⟨6430,pc⟩ = false := by
    simp [shots] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> rfl
  have x := (shotFlag 836).zero a reach pos (early _) rfl
  have y := (shotFlag 837).zero d reach pos (early _) rfl
  have pass := List.all_eq_true.mp (List.all_eq_true.mp all pc mem) b (by cases b <;> simp)
  refine GuidanceDispatch.check_sound (base := s.stack) pass pos rfl ?_
  intro k v h
  simp only [List.lookup_cons] at h
  split at h
  · simp_all [f,shotFlag]
  · split at h
    · simp_all [f,shotFlag]
    · contradiction

/-- Exact automatic intervals. Omitted inputs are unconstrained. The
output patch records even zero writes and the last syscom setting. -/
structure Patch where
  regs : Store := []
  sys : Option Bool := none
  deriving DecidableEq, Inhabited

def Patch.read (x : Patch) (s : State) (k : Slot) :=
  (x.regs.lookup k).getD (s.regs.read k)

def Patch.Matches (x : Patch) (s t : State) :=
  t.names = s.names ∧ t.syscomEnabled = x.sys.getD s.syscomEnabled ∧
  ∀ k, t.regs.read k = x.read s k

private def put (r : Store) (k : Slot) (v : Int) := (k,v) :: r.filter (·.1 != k)

private def update (x : Patch) (k : Slot) (v : Int) := {x with regs := put x.regs k v}

private theorem update_ok {s t : State} {x : Patch} (h : x.Matches s t) (k : Slot) (v : Int) :
    (update x k v).Matches s {t with regs := t.regs.write k v} := by
  refine ⟨h.1,h.2.1,fun j => ?_⟩
  by_cases eq : j = k <;>
    simp [Patch.read,update,put,List.lookup_cons,Store.read_write,Store.lookupFilter x.regs (· != k) j,
      h.2.2,eq,beq_false_of_ne]

private def agrees (x y : Patch) :=
  x.sys == y.sys && x.regs.all (fun (k,v) => y.regs.lookup k == some v) &&
    y.regs.all (fun (k,v) => x.regs.lookup k == some v)

private theorem lookup_mem {xs : Store} {k : Slot} {v : Int} (h : xs.lookup k = some v) :
    (k,v) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨j,n⟩ := p
    simp only [List.lookup_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

private theorem agrees_sound {x y : Patch} (ok : agrees x y) {s t : State}
    (h : x.Matches s t) : y.Matches s t := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have same (k : Slot) : x.regs.lookup k = y.regs.lookup k := by
    cases a : x.regs.lookup k with
    | some v => exact (ok.1.2 (k,v) (lookup_mem a)).symm
    | none =>
      cases b : y.regs.lookup k with
      | none => rfl
      | some v => exact a.symm.trans (ok.2 (k,v) (lookup_mem b))
  exact ⟨h.1,by rw [← ok.1.1]; exact h.2.1,fun k => by rw [h.2.2,Patch.read,same]; rfl⟩

open EventNecessity (eval eval_sound)
open GuidanceDispatch (Knows)

private def get (x : Patch) (r : Store) (k : Slot) := (x.regs.lookup k).or (r.lookup k)

private theorem get_ok {x : Patch} {r : Store} {s t : State}
    (h : x.Matches s t) (known : Knows r s.regs) :
    ∀ k v, get x r k = some v → t.regs.read k = v := by
  intro k v hv
  rw [h.2.2,Patch.read]
  cases a : x.regs.lookup k <;> simp [get,a] at hv ⊢
  · exact known _ _ hv
  · exact hv

private def follow (rec : Cursor → List Cursor → Patch → Bool) (r : Store)
    (c : Cursor) (ks : List Cursor) (x : Patch) : Op → Bool
  | .nar .. | .event .. => rec ⟨c.scene,c.pc+1⟩ ks x
  | .syscom b => rec ⟨c.scene,c.pc+1⟩ ks {x with sys := some b}
  | .set k e => (eval (get x r) e).any fun v => rec ⟨c.scene,c.pc+1⟩ ks (update x k v)
  | .go j => rec ⟨c.scene,j⟩ ks x
  | .jump sc j => rec ⟨sc,j⟩ ks x
  | .call sc j => rec ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩::ks) x
  | .ret => match ks with
    | [] => false
    | k::tail => rec k tail x
  | .test e j =>
    let arm := fun b => rec ⟨c.scene,if b then c.pc+1 else j⟩ ks x
    match eval (get x r) e with
    | some n => arm (n != 0)
    | none => arm true && arm false
  | _ => false

private def quiet (op : Op) :=
  ![g 0,g 32,f 29].any (op.destination == some ·)

private def walk (p : Program) (r : Store) (dst : Cursor) (out : Patch) :
    Nat → Cursor → List Cursor → Patch → Bool
  | 0, _, _, _ => false
  | n+1, c, ks, x =>
    if c == dst then ks.isEmpty && agrees x out
    else (p.fetch c).any fun i => quiet i.op && follow (walk p r dst out n) r c ks x i.op

/-- No inventory, spend or meeting write can be hidden between checkpoints. -/
inductive Quiet (p : Program) : State → Nat → Prop where
  | stop (s) : Quiet p s 0
  | next {s t : State} {c i n} : s.cursor = some c → p.fetch c = some i → quiet i.op →
      transition p s .advance = some t → Quiet p t n → Quiet p s (n+1)

def Ends (p : Program) (s u : State) (dst : Cursor) (out : Patch) :=
  ∃ n t, replay p u (List.replicate n .advance) = some t ∧
    t.cursor = some dst ∧ t.stack = s.stack ∧ out.Matches s t ∧ Quiet p u n

private theorem walk_sound {p r dst out n c ks x} {s u : State}
    (ok : walk p r dst out n c ks x) (cur : u.cursor = some c)
    (stk : u.stack = ks ++ s.stack) (known : Knows r s.regs) (h : Patch.Matches x s u) :
    Ends p s u dst out := by
  induction n generalizing u c ks x with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · simp at ok
      rename_i eq
      exact ⟨0,u,rfl,cur.trans (congrArg some (eq_of_beq eq)),by simpa [ok.1] using stk,
        agrees_sound ok.2 h,.stop _⟩
    cases fetch : p.fetch c <;> simp only [fetch,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i i
    obtain ⟨clean,ok⟩ := Bool.and_eq_true_iff.mp ok
    have go {d us y} (pass : walk p r dst out n d us y) (t : State)
        (step : transition p u .advance = some t) (pos : t.cursor = some d)
        (st : t.stack = us ++ s.stack) (reg : Patch.Matches y s t) : Ends p s u dst out := by
      obtain ⟨m,v,run,cursor,stack,post,q⟩ := ih pass pos st reg
      exact ⟨m+1,v,by rw [List.replicate_succ,replay,step]; exact run,cursor,stack,post,.next cur fetch clean step q⟩
    cases op : i.op <;> simp [op,follow] at ok
    case ret =>
      cases ks with
      | nil => contradiction
      | cons k tail =>
        exact go ok {u with cursor := some k,stack := tail ++ s.stack}
          (by simp [transition,cur,fetch,op,execute,stk]) rfl rfl h
    case test e j =>
      let d := Cursor.mk c.scene (if e.eval u.regs = 0 then j else c.pc+1)
      have pass : walk p r dst out n d ks x := by
        split at ok
        · rename_i bound
          unfold d; rw [eval_sound (get_ok h known) bound]
          exact ok
        · simp at ok
          unfold d
          split <;> simp [ok]
      exact go pass {u with cursor := some d}
        (by simp [transition,cur,fetch,op,execute,d]; split <;> simp [*]) rfl stk h
    case set k e =>
      cases val : eval (get x r) e <;> simp [val] at ok
      exact go ok {u with cursor := some ⟨c.scene,c.pc+1⟩,regs := u.regs.write k (e.eval u.regs)}
        (by simp [transition,cur,fetch,op,execute]) rfl stk
        (by rw [eval_sound (get_ok h known) val]; exact update_ok h _ _)
    all_goals
      have step : ∃ t, transition p u .advance = some t ∧
          ∃ d us y, walk p r dst out n d us y ∧ t.cursor = some d ∧
            t.stack = us ++ s.stack ∧ Patch.Matches y s t := by
        simp [transition,cur,fetch,op,execute,stk]
        first | exact ⟨_,_,_,ok,rfl,rfl,h⟩ | exact ⟨_,_,_,ok,rfl,rfl,h.1,rfl,h.2.2⟩
      obtain ⟨t,a,d,us,y,b,z,v,w⟩ := step
      exact go b t a z v w

private def pick (p : Program) (src dst : Cursor) (arity i : Nat) (r : Store) (out : Patch) :=
  match (p.fetch src).map Instr.op with
  | some (.menu k os) => k == f 1089 && os.size == arity && i < arity &&
    walk p r dst out 800 ⟨src.scene,src.pc+1⟩ [] {regs := [(f 1089,i)]}
  | _ => false

def Picked (p : Program) (s : State) (i : Nat) (dst : Cursor) (out : Patch) :=
  ∃ u, transition p s (.choose i) = some u ∧ Ends p s u dst out

private theorem pick_sound {p src dst arity i r out} {s : State}
    (ok : pick p src dst arity i r out) (pos : s.cursor = some src)
    (known : Knows r s.regs) : Picked p s i dst out := by
  cases fetch : p.fetch src <;> simp [pick,fetch] at ok
  rename_i ins
  cases op : ins.op <;> simp [op] at ok
  obtain ⟨⟨⟨rfl,size⟩,lt⟩,pass⟩ := ok
  refine ⟨{s with cursor := some ⟨src.scene,src.pc+1⟩,regs := s.regs.write (f 1089) i},
    by simp [transition,pos,fetch,op,execute,guard,size,lt],walk_sound pass rfl rfl known ?_⟩
  exact update_ok (x := {}) (t := s) ⟨rfl,rfl,fun _ => rfl⟩ _ _

structure Join where
  src : Cursor
  dst : Cursor
  arity : Nat
  bits : List Slot
  inputs : Store
  effects : Store → Nat → Store
  sys : Option Bool := none

def Join.patch (j : Join) (r : Store) (i : Nat) : Patch :=
  ⟨(f 1089,i) :: j.effects r i,j.sys⟩

private def corridor (r : Store) (i : Nat) : Store :=
  [(f 1118,0),(f 1112,1),(f 1119,6),(f 1108,0),(f 1109,4),(f 1110,26),(f 1111,6)] ++
  (if r.read (f 842) == 0 then [(f 844,1)] else []) ++
  (if i == 1 then [(f 843,1)] else [])

def joins : List Join := [
  ⟨⟨424,80⟩,⟨424,339⟩,3,[],[(f 306,0),(f 17,1)],fun _ i => [(f 816,i)],none⟩,
  ⟨⟨425,606⟩,⟨426,105⟩,2,[f 8,f 839,f 842,f 843],[],corridor,some true⟩,
  ⟨⟨425,638⟩,⟨426,105⟩,2,[f 8,f 839,f 842],[],fun r _ => corridor r 0,some true⟩,
  ⟨⟨4418,242⟩,⟨4418,417⟩,2,[f 406,f 407],[],fun _ i =>
    if i == 1 then [(f 406,1),(f 407,1)] else [],none⟩,
  ⟨⟨4418,270⟩,⟨4418,417⟩,2,[f 406],[],fun _ i =>
    if i == 0 then [(f 406,1)] else [],none⟩]

def arms (p : Program) (j : Join) :=
  FlagBits.audit (j.bits.contains ·) p && (MenuPath.rows j.bits).all fun r =>
    (List.range j.arity).all fun i =>
      pick p j.src j.dst j.arity i (j.inputs ++ r) (j.patch r i)

/-- 4418 can return before overwriting F406/F407. Its unique physical
caller is therefore part of the read-flow certificate. -/
private def caller : Cursor := ⟨418,189⟩
private def callOK (sc pc : Nat) : Op → Bool
  | .call target _ => sc != 4418 && (target != 4418 || (Cursor.mk sc (pc+1)) == caller)
  | .jump target _ => target != 4418
  | _ => true

private def frames (p : Program) :=
  p.entries.all (·.scene != 4418) &&
  GlobalInvariants.checkProgramAt p (fun sc pc i => callOK sc pc i.op) (fun _ _ _ => true)

private def Framed (s : State) :=
  (∀ d ∈ s.stack, d.scene ≠ 4418) ∧
  (∀ d, s.cursor = some d → d.scene = 4418 → s.stack.head? = some caller)

private theorem frame {p : Program} (ok : frames p = true)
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
    apply execute_cases (motive := fun o _ u => callOK c.scene c.pc o = true → Framed u) run <;> intros
    all_goals try exact ⟨back,by simp; exact here⟩
    all_goals try solve | simp [Framed,title]
    all_goals rename_i h
    all_goals simp [callOK] at h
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

private abbrev Delta := Slot × Option Int × Option Int

private def deltas (j : Join) (r : Store) (i : Nat) : List Delta :=
  let x := j.patch r 0
  let y := j.patch r i
  (x.regs ++ y.regs).map fun (k,_) => (k,get x r k,get y r k)

private def inventory (j : Join) : List Delta :=
  (MenuPath.rows j.bits).flatMap fun r =>
    (List.range j.arity).flatMap (deltas j r)

open ReadFlow in
private def silent (p : Program) (graph : Solver.Graph) (obs : Observers) (j : Join)
    (k : Slot) (x y : Int) :=
  let rows := summaries graph obs k x y
  let cert := summaryTable p obs (fun c => rows[graph.vertex c]!)
  let tab := tabOf cert
  k.bank != .g && closedCheckCode p obs k x y cert && !(tab j.dst).hazard &&
    (!(tab j.dst).returns || (j.src.scene == 4418 && !(tab caller).hazard && !(tab caller).returns))

def agreement (p : Program) (graph : Solver.Graph) (obs : ReadFlow.Observers) (j : Join) :=
  arms p j && frames p &&
  (inventory j).all ((inventory j).eraseDups.contains ·) && (inventory j).eraseDups.all fun (k,x,y) =>
    if x == y then true else match x,y with
    | some v,some w => silent p graph obs j k v w
    | _,_ => false

private theorem found {r : Store} {k : Slot} {v : Int}
    (h : r.lookup k = some v) : ∃ a ∈ r, a.1 = k := ⟨_,lookup_mem h,rfl⟩

private theorem knows_append {r u regs : Store} (l : Knows r regs) (h : Knows u regs) :
    Knows (r ++ u) regs := by
  intro k v hv
  rw [List.lookup_append] at hv
  cases a : r.lookup k <;> simp [a] at hv
  · exact h _ _ hv
  · subst v; exact l _ _ a

/-- Every arm agrees with arm zero at the next prompt on all observable
registers, even when the incoming history and unrelated store are unknown. -/
theorem agreement_sound {p graph obs j} {s : State} {names : NameMode} {i : Nat}
    (ok : agreement p graph obs j) (reach : Reachable p {names} s)
    (pos : s.cursor = some j.src) (pre : Knows j.inputs s.regs)
    (arity : 0 < j.arity) (lt : i < j.arity) :
    ∃ a b n m u t, transition p s (.choose 0) = some a ∧ transition p s (.choose i) = some b ∧
      replay p a (List.replicate n .advance) = some u ∧ replay p b (List.replicate m .advance) = some t ∧
      u.cursor = some j.dst ∧ t.cursor = u.cursor ∧ u.stack = s.stack ∧ t.stack = u.stack ∧
      u.names = t.names ∧ u.syscomEnabled = t.syscomEnabled ∧
      ∀ k, u.regs.read k ≠ t.regs.read k → k.bank ≠ .g ∧
        ¬ ReadFlow.Exposed (ReadFlow.programFlow p obs k (u.regs.read k) (t.regs.read k)) (j.dst::u.stack) := by
  simp only [agreement,arms,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨bits,all⟩,frameOK⟩,subset⟩,safe⟩ := ok
  let r := MenuPath.image j.bits s.regs
  have mem : r ∈ MenuPath.rows j.bits :=
    MenuPath.image_mem fun k hk => FlagBits.binary bits reach k (by simpa using hk)
  have known : Knows r s.regs := by
    intro k v h
    exact (lookup_mem h |> List.mem_map.mp |> fun ⟨_,_,eq⟩ => by cases eq; rfl)
  have run (a : Nat) (ha : a < j.arity) :=
    pick_sound (all r mem a (List.mem_range.mpr ha)) pos (knows_append pre known)
  obtain ⟨a,sa,n,u,ua,cu,su,hu,_⟩ := run 0 arity
  obtain ⟨b,sb,m,t,tb,ct,st,ht,_⟩ := run i lt
  refine ⟨a,b,n,m,u,t,sa,sb,ua,tb,cu,ct.trans cu.symm,su,st.trans su.symm,
    hu.1.trans ht.1.symm,hu.2.1.trans ht.2.1.symm,?_⟩
  intro k ne
  have keys : ∃ a ∈ (j.patch r 0).regs ++ (j.patch r i).regs, a.1 = k := by
    rw [hu.2.2,ht.2.2,Patch.read,Patch.read] at ne
    cases x : (j.patch r 0).regs.lookup k with
    | some v =>
      obtain ⟨a,h,e⟩ := found x
      exact ⟨a,List.mem_append_left _ h,e⟩
    | none =>
      cases y : (j.patch r i).regs.lookup k with
      | some v =>
        obtain ⟨a,h,e⟩ := found y
        exact ⟨a,List.mem_append_right _ h,e⟩
      | none => simp [x,y] at ne
  obtain ⟨⟨l,v⟩,h,rfl⟩ := keys
  have d := safe (l,get (j.patch r 0) r l,get (j.patch r i) r l) (by
    apply subset
    simp only [inventory,List.mem_flatMap]
    exact ⟨r,mem,i,List.mem_range.mpr lt,List.mem_map.mpr ⟨_,h,rfl⟩⟩)
  have vx := get_ok hu known l
  have vy := get_ok ht known l
  cases x : get (j.patch r 0) r l <;> cases y : get (j.patch r i) r l <;> simp [x,y] at d
  · simp [get] at x y
    rcases List.mem_append.mp h with m|m
    · exact False.elim (x.1 _ _ m rfl)
    · exact False.elim (y.1 _ _ m rfl)
  rename_i v₁ v₂
  rw [vx _ x,vy _ y,su]
  have diff : v₁ ≠ v₂ := by simpa [vx _ x,vy _ y] using ne
  have pass : silent p graph obs j l v₁ v₂ := by simpa [diff] using d
  simp only [silent,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at pass
  obtain ⟨⟨⟨bank,closed⟩,hz⟩,ret⟩ := pass
  refine ⟨bank,ReadFlow.no_exposure (ReadFlow.closedCheckCode_sound closed) ⟨hz,?_⟩⟩
  intro returns
  obtain ⟨⟨sc,a⟩,b⟩ := ret.resolve_left (by simp [returns])
  have head := (reach.invariant (frame frameOK) (by simp [Framed])).2 _ pos sc
  cases stack : s.stack with
  | nil => simp [stack] at head
  | cons c cs =>
    simp [stack] at head
    subst c
    exact ⟨a,by simp [b]⟩

/-- F29 also has an archive restore in AFTER STORY. All writers of either
flag must enter a region that cannot return to either decision. -/
private def late : Fence where
  terminal c :=
    let sc := c.scene
    (sc == 6428 && ((1388 ≤ c.pc && c.pc ≤ 1390) || 1417 ≤ c.pc)) ||
    (sc == 6729 && 167 ≤ c.pc) || sc == 444 || (1426 ≤ sc && sc ≤ 1518) ||
    (6429 ≤ sc && sc ≤ 6514) || (6800 ≤ sc && sc ≤ 6803) || sc == 7200 || sc == 7300
  helper sc := [1006,1008,1009,3001,6900,7000,7100,9035,9054,9070,9074,9079,9081,9082,9600,9999].contains sc
  jumps := true

private def markOK (c : Cursor) (op : Op) :=
  (op.destination != some (f 26) && op.destination != some (f 29)) ||
    (late.terminal {c with pc := c.pc+1} && (op matches .set ..))

def fresh (p : Program) :=
  p.mode.bank == .g && late.check p &&
    GlobalInvariants.checkProgramAt p (fun sc pc i => markOK ⟨sc,pc⟩ i.op) (fun _ _ _ => true)

private theorem initial {p : Program} {s : State} {names : NameMode} {k : Slot} {c : Cursor}
    (ok : fresh p) (reach : Reachable p {names} s) (pos : s.cursor = some c)
    (early : late.terminal c = false) (main : late.helper c.scene = false)
    (key : k = f 26 ∨ k = f 29) : s.regs.read k = 0 := by
  simp only [fresh,Bool.and_eq_true,beq_iff_eq] at ok
  have bank : k.bank = .f := by rcases key with rfl|rfl <;> rfl
  have zero (u : State) : (title p u).regs.read k = 0 := by
    have ne : k ≠ p.mode := by intro h; rw [h,ok.1.1] at bank; contradiction
    simp only [title,GlobalInvariants.titleUpdate_read_ne ne]
    rw [Store.read,Store.lookupFilter u.regs (·.bank == .g) k,bank]; rfl
  suffices late.Trapped s ∨ s.regs.read k = 0 from this.resolve_left (late.outside pos early main)
  refine reach.invariant (P := fun v => late.Trapped v ∨ v.regs.read k = 0) ?_ (.inr rfl)
  intro u t step h
  rcases h with trap | h
  · exact (late.check_sound ok.1.2 trap step).imp_right (by rintro rfl; exact zero _)
  obtain ⟨a,run⟩ := step
  cases cur : u.cursor with
  | none =>
    cases a <;> simp [transition,cur,enterTitle] at run
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at run
    split at run <;> cases run
    right
    rw [Store.read,Store.lookupFilter u.regs (·.bank == .g) k,bank]; rfl
  | some d =>
    cases fetch : p.fetch d <;> simp [transition,cur,fetch] at run
    rename_i i
    have law := GlobalInvariants.checkProgramAt_sound ok.2 (fun _ _ _ _ _ _ _ _ _ => rfl) fetch
    simp only [markOK,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at law
    rcases law with ne | ⟨inside,set⟩
    · have diff : i.op.destination ≠ some k := by rcases key with rfl|rfl; exact ne.1; exact ne.2
      right
      revert diff
      apply execute_cases (motive := fun op _ v => op.destination ≠ some k → v.regs.read k = 0) run <;> intros
      all_goals try first | exact zero _ | exact h | split <;> first | exact zero _ | exact h
      all_goals rename_i diff
      all_goals simp [Op.destination] at diff; simp [Store.read_write,Ne.symm diff,h]
    · cases op : i.op <;> simp [op] at set
      cases a <;> simp [op,execute] at run
      subst t
      exact .inl (late.trapped rfl inside)

structure Day where
  scene : Nat
  gate : Nat
  empty : Nat
  flag : Nat
  meet : Nat
  joinPc : Nat

def first : Day := ⟨6429,144,169,150,200,206⟩
def wish : Day := ⟨6729,107,135,113,166,167⟩
def Day.atPc (d : Day) (pc : Nat) : Cursor := ⟨d.scene,pc⟩
def positive := Expr.bin .gt (.read (g 0)) (.lit 0)
private def subOne := Expr.bin .sub (.read (g 0)) (.lit 1)

private def segment (p : Program) (a b : Cursor) (r : Store := []) (out : Patch := {}) :=
  walk p r b out 512 a [] {}

private theorem segment_sound {p a b r out} {s : State} (ok : segment p a b r out)
    (pos : s.cursor = some a) (pre : Knows r s.regs) : Ends p s s b out :=
  walk_sound ok pos rfl pre ⟨rfl,rfl,fun _ => rfl⟩

private def instr (p : Program) (a : Cursor) (op : Op) :=
  (p.fetch a).map Instr.op == some op

private theorem step {p a op} {s : State} (ok : instr p a op) (pos : s.cursor = some a) :
    transition p s .advance = execute p s a op .advance := by
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some.mp (beq_iff_eq.mp ok)
  simp [transition,pos,h]

private def debit (p : Program) (d : Day) :=
  instr p (d.atPc d.gate) (.test positive d.empty) &&
  segment p (d.atPc (d.gate+1)) (d.atPc d.flag) [(g 32,0)] &&
  instr p (d.atPc d.flag) (.set (g 32) (.lit 1)) &&
  instr p (d.atPc (d.flag+1)) (.set (g 0) subOne) &&
  segment p (d.atPc (d.flag+2)) (d.atPc d.meet) [] {sys := some true}

private def meeting (p : Program) (d : Day) :=
  instr p (d.atPc d.meet) (.set (f 29) (.lit 1)) &&
  segment p (d.atPc (d.meet+1)) (d.atPc d.joinPc)

private def dayWrites : Store := [(f 1108,0),(f 1109,4),(f 1110,29),(f 1111,2),(f 1112,1)]
private def planWrites (b : Bool) : Patch :=
  ⟨[(f 1089,(b.toNat : Int)),(f 1118,0)] ++ (if b then [(f 26,1)] else []) ++ dayWrites,some true⟩

private def strategyInput : Store := [(g 2,1),(g 32,0),(f 26,0)]
private def strategyEnd (b : Bool) := first.atPc (if b then first.gate else first.joinPc)

def strategy (p : Program) :=
  fresh p && debit p first && meeting p first &&
  segment p (first.atPc first.empty) (first.atPc first.meet) [(g 0,0)] &&
  [false,true].all fun b => pick p ⟨6428,1398⟩ (strategyEnd b) 2 b.toNat strategyInput (planWrites b)

def second (p : Program) :=
  fresh p && debit p wish && meeting p wish &&
  segment p ⟨6729,0⟩ (wish.atPc wish.gate) [(g 2,1),(g 32,0),(f 24,0)] ⟨dayWrites,some true⟩

/-- A quiet interval records both the automatic replay and the absence of
any other G0, G32 or F29 write. -/
def Gap (p : Program) (s t : State) :=
  ∃ n, replay p s (List.replicate n .advance) = some t ∧ Quiet p s n

def Paid (p : Program) (d : Day) (s m : State) :=
  ∃ u a b v, transition p s .advance = some u ∧ Gap p u a ∧ a.cursor = some (d.atPc d.flag) ∧
    a.regs.read (g 32) = 0 ∧ transition p a .advance = some b ∧ b.regs.read (g 32) = 1 ∧
    b.cursor = some (d.atPc (d.flag+1)) ∧ b.regs.read (g 0) = s.regs.read (g 0) ∧
    transition p b .advance = some v ∧ v.regs.read (g 0) = s.regs.read (g 0) - 1 ∧ Gap p v m

private theorem paid_sound {p d} {s : State} (ok : debit p d)
    (pos : s.cursor = some (d.atPc d.gate)) (stock : s.regs.read (g 0) > 0)
    (flag : s.regs.read (g 32) = 0) :
    ∃ m, Paid p d s m ∧ m.cursor = some (d.atPc d.meet) ∧ m.stack = s.stack ∧
      m.regs.read (g 32) = 1 ∧ m.regs.read (g 0) = s.regs.read (g 0) - 1 ∧
      m.regs.read (f 29) = s.regs.read (f 29) ∧ m.regs.read (f 26) = s.regs.read (f 26) := by
  simp only [debit,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨test,prev⟩,set⟩,sub⟩,post⟩ := ok
  let u := {s with cursor := some (d.atPc (d.gate+1))}
  have enter : transition p s .advance = some u := by
    rw [step test pos]
    simp [execute,positive,Expr.eval,truth,stock,u,Day.atPc]
  have known : Knows [(g 32,0)] u.regs := by
    intro k v h; simp [List.lookup_cons] at h; split at h <;> simp_all [u]
  obtain ⟨n,a,ra,ca,sa,ha,qa⟩ := segment_sound (s := u) prev rfl known
  have same (k) : a.regs.read k = s.regs.read k := ha.2.2 k
  let b := {a with cursor := some (d.atPc (d.flag+1)),regs := a.regs.write (g 32) 1}
  let v := {b with cursor := some (d.atPc (d.flag+2)),regs := b.regs.write (g 0) (s.regs.read (g 0)-1)}
  have sb : transition p a .advance = some b := by rw [step set ca]; rfl
  have sv : transition p b .advance = some v := by
    rw [step sub (s := b) rfl]
    simp [execute,subOne,Expr.eval,b,v,g,Store.read_write,Day.atPc,same]
  obtain ⟨l,m,rm,cm,sm,hm,qm⟩ := segment_sound (s := v) post rfl (by intro k w h; contradiction)
  have endRead (k) : m.regs.read k = v.regs.read k := hm.2.2 k
  refine ⟨m,⟨u,a,b,v,enter,⟨n,ra,qa⟩,ca,(same _).trans flag,sb,?_,rfl,?_,sv,?_,l,rm,qm⟩,
    cm,sm.trans sa,?_⟩
  all_goals simp [endRead,v,b,f,g,Store.read_write,same]

def Met (p : Program) (d : Day) (s t : State) :=
  s.cursor = some (d.atPc d.meet) ∧ s.regs.read (f 29) = 0 ∧
  ∃ u, transition p s .advance = some u ∧ u.regs.read (f 29) = 1 ∧ Gap p u t

private theorem met_sound {p d} {s : State} (ok : meeting p d)
    (pos : s.cursor = some (d.atPc d.meet)) (zero : s.regs.read (f 29) = 0) :
    ∃ t, Met p d s t ∧ t.cursor = some (d.atPc d.joinPc) ∧ t.stack = s.stack ∧
      ∀ k, t.regs.read k = if k = f 29 then 1 else s.regs.read k := by
  obtain ⟨set,rest⟩ := Bool.and_eq_true_iff.mp ok
  let u := {s with cursor := some (d.atPc (d.meet+1)),regs := s.regs.write (f 29) 1}
  have move : transition p s .advance = some u := by rw [step set pos]; rfl
  obtain ⟨n,t,run,ct,st,ht,qt⟩ := segment_sound (s := u) rest rfl (by intro k v h; contradiction)
  refine ⟨t,⟨pos,zero,u,move,by simp [u,Store.read_write],n,run,qt⟩,ct,st,fun k => ?_⟩
  exact (ht.2.2 k).trans (Store.read_write s.regs (f 29) k 1)

def Settlement (p : Program) (d : Day) (s t : State) :=
  (∃ m, (if s.regs.read (g 0) > 0 then Paid p d s m else Gap p s m) ∧ Met p d m t) ∧
  t.cursor = some (d.atPc d.joinPc) ∧ t.stack = s.stack ∧
  t.regs.read (f 26) = s.regs.read (f 26) ∧ t.regs.read (f 29) = 1 ∧
  t.regs.read (g 32) = (if s.regs.read (g 0) > 0 then 1 else 0) ∧
  t.regs.read (g 0) = s.regs.read (g 0) - t.regs.read (g 32)

private theorem settle {p d} {s : State} (deb : debit p d) (meet : meeting p d)
    (pos : s.cursor = some (d.atPc d.gate)) (flag : s.regs.read (g 32) = 0)
    (zero : s.regs.read (f 29) = 0)
    (stock : s.regs.read (g 0) > 0 ∨
      (s.regs.read (g 0) = 0 ∧ segment p (d.atPc d.empty) (d.atPc d.meet) [(g 0,0)])) :
    ∃ t, Settlement p d s t := by
  rcases stock with h | ⟨h,pass⟩
  · obtain ⟨m,pay,cm,sm,a,b,c,e⟩ := paid_sound deb pos h flag
    obtain ⟨t,met,ct,st,reads⟩ := met_sound meet cm (c.trans zero)
    refine ⟨t,⟨m,by simpa [h] using pay,met⟩,ct,st.trans sm,?_⟩
    simp [reads,a,b,e,h,f,g] at *
    simp [h]
  · have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp deb).1).1).1).1
    let u := {s with cursor := some (d.atPc d.empty)}
    have move : transition p s .advance = some u := by
      rw [step test pos]; simp [execute,positive,Expr.eval,truth,h,u,Day.atPc]
    have known : Knows [(g 0,0)] u.regs := by
      intro k v a; simp [List.lookup_cons] at a; split at a <;> simp_all [u]
    obtain ⟨n,m,run,cm,sm,hm,qm⟩ := segment_sound (s := u) pass rfl known
    have same (k) : m.regs.read k = s.regs.read k := hm.2.2 k
    obtain ⟨t,met,ct,st,reads⟩ := met_sound meet cm ((same _).trans zero)
    have gap : Gap p s m := by
      obtain ⟨i,fetch,op⟩ := Option.map_eq_some.mp (beq_iff_eq.mp test)
      exact ⟨n+1,by rw [List.replicate_succ,replay,move]; exact run,
        .next pos fetch (by rw [op]; rfl) move qm⟩
    refine ⟨t,⟨m,by simpa [h] using gap,met⟩,ct,st.trans sm,?_⟩
    simp [reads,same,h,flag,f,g] at *

private theorem known3 {r : Store} {a b c : Slot} {x y z : Int}
    (ha : r.read a = x) (hb : r.read b = y) (hc : r.read c = z) :
    Knows [(a,x),(b,y),(c,z)] r := by
  intro k v h
  have mem := lookup_mem h
  simp at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

/-- Both answers and both inventory classes. In particular the empty
second arm still meets, with no debit and no change to G32. -/
theorem strategy_sound {p : Program} {s : State} {names : NameMode} (ok : strategy p)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨6428,1398⟩)
    (owned : s.regs.read (g 2) = 1) (free : s.regs.read (g 32) = 0)
    (stock : 0 ≤ s.regs.read (g 0)) (b : Bool) :
    ∃ u v t, transition p s (.choose b.toNat) = some u ∧ Gap p u v ∧
      (if b then v.cursor = some (first.atPc first.gate) ∧
        v.regs.read (g 0) = s.regs.read (g 0) ∧ Settlement p first v t else v = t) ∧
      t.cursor = some (first.atPc first.joinPc) ∧ t.stack = s.stack ∧
      t.regs.read (f 26) = b.toNat ∧ t.regs.read (f 29) = b.toNat ∧
      t.regs.read (g 32) = (if b && s.regs.read (g 0) > 0 then 1 else 0) ∧
      t.regs.read (g 0) = s.regs.read (g 0) - t.regs.read (g 32) := by
  simp only [strategy,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨fr,deb⟩,meet⟩,empty⟩,all⟩ := ok
  have a := initial (k := f 26) fr reach pos rfl rfl (.inl rfl)
  have z := initial (k := f 29) fr reach pos rfl rfl (.inr rfl)
  obtain ⟨u,move,n,v,run,cv,sv,hv,q⟩ := pick_sound
    (List.all_eq_true.mp all b (by cases b <;> simp)) pos (known3 owned free a)
  have same : v.regs.read (g 0) = s.regs.read (g 0) := by rw [hv.2.2]; cases b <;> rfl
  have mark : v.regs.read (g 32) = 0 := by rw [hv.2.2]; cases b <;> exact free
  have zero : v.regs.read (f 29) = 0 := by rw [hv.2.2]; cases b <;> exact z
  cases b with
  | false =>
    refine ⟨u,v,v,move,⟨n,run,q⟩,rfl,cv,sv,?_,zero,mark,by simp [same,mark]⟩
    rw [hv.2.2]; exact a
  | true =>
    obtain ⟨t,settled⟩ := settle deb meet cv mark zero (by
      rw [same]
      by_cases h : s.regs.read (g 0) > 0
      · exact .inl h
      · exact .inr ⟨by omega,empty⟩)
    refine ⟨u,v,t,move,⟨n,run,q⟩,⟨cv,same,settled⟩,settled.2.1,settled.2.2.1.trans sv,?_⟩
    have one : v.regs.read (f 26) = 1 := by rw [hv.2.2]; rfl
    simpa [same,one] using settled.2.2.2

/-- F24 selects the other story arm at 6729:7, before the wish. -/
theorem wish_sound {p : Program} {s : State} {names : NameMode} (ok : second p)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨6729,0⟩)
    (route : s.regs.read (f 24) = 0) (owned : s.regs.read (g 2) = 1)
    (free : s.regs.read (g 32) = 0) (stock : s.regs.read (g 0) > 0) :
    ∃ v t, Gap p s v ∧ v.cursor = some (wish.atPc wish.gate) ∧
      v.regs.read (g 0) = s.regs.read (g 0) ∧ Settlement p wish v t := by
  simp only [second,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨fr,deb⟩,meet⟩,start⟩ := ok
  have z := initial (k := f 29) fr reach pos rfl rfl (.inr rfl)
  obtain ⟨n,v,run,cv,_,hv,q⟩ := segment_sound start pos (known3 owned free route)
  have same : v.regs.read (g 0) = s.regs.read (g 0) := by rw [hv.2.2]; rfl
  obtain ⟨t,done⟩ := settle deb meet cv (by rw [hv.2.2]; exact free)
    (by rw [hv.2.2]; exact z) (.inl (by rwa [same]))
  exact ⟨v,t,⟨n,run,q⟩,cv,same,done⟩

end Clannad.Verify.HiddenOutcome
