import Clannad.EndingFlow

namespace Clannad.MenuPath

/-- A required asset is discharged only at its actual background event. -/
def pending (p : Program) (pos : Option Cursor) (need : Option Nat) : Option Nat :=
  match need with
  | none => none
  | some asset =>
    if (pos.bind p.fetch).any (·.op == .event (.background asset)) then none else need

/-- Only automatic steps may occur between the optional initial answer and
the destination. In particular neither a menu nor a dialog can be crossed. -/
inductive Auto (p : Program) (barriers : List Cursor) : Option Nat → State → State → Prop where
  | done (s) : Auto p barriers none s s
  | more {s t u need} : s.cursor.all (· ∉ barriers) → transition p s .advance = some t →
      Auto p barriers (pending p s.cursor need) t u → Auto p barriers need s u

structure Goal where
  sites : List Cursor
  levels : Store := []
  barriers : List Cursor := []
  asset : Option Nat := none

-- An empty site list requests a return through the original caller.
def Goal.Ends (g : Goal) (base : List Cursor) (t : State) : Prop :=
  (if g.sites.isEmpty then t.cursor = base.head? ∧ t.stack = base.tail
   else (∃ c ∈ g.sites, t.cursor = some c) ∧ t.stack = base) ∧
  ∀ kv ∈ g.levels, t.regs.read kv.1 = kv.2

def Knows (r regs : Store) := ∀ k, (r.lookup k).isSome = true → r.read k = regs.read k

private def update (r : Store) (k : Slot) (e : Expr) : Store :=
  let rest := r.filter (·.1 != k)
  if Ending.readsOnly (fun x => (r.lookup x).isSome) e then (k,e.eval r) :: rest else rest

private theorem updated {r regs : Store} (h : Knows r regs) (k : Slot) (e : Expr) :
    Knows (update r k e) (regs.write k (e.eval regs)) := by
  intro x hx
  rw [Store.read_write]
  have f := Store.lookupFilter r (· != k) x
  cases b : Ending.readsOnly (fun x => (r.lookup x).isSome) e <;>
    by_cases eq : x = k <;> simp [update, b, Store.read, List.lookup_cons, f, eq, beq_false_of_ne] at hx ⊢
  all_goals first | exact Ending.eval_eq_on_reads h b | exact h x (by simpa using hx)

private def levelOK (g : Goal) (r : Store) :=
  g.levels.all fun kv => (r.lookup kv.1).isSome && r.read kv.1 == kv.2

private theorem level_sound {g : Goal} {r regs : Store} (h : Knows r regs) (ok : levelOK g r) :
    ∀ kv ∈ g.levels, regs.read kv.1 = kv.2 := by
  intro kv mem
  obtain ⟨hit,value⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok kv mem)
  exact (h _ hit).symm.trans (eq_of_beq value)

-- A failed first conjunct settles a location test even when the
-- location bit itself is unknown (notably at skill level two).
private def dead (r : Store) : Expr → Bool
  | .bin .and x _ => Ending.readsOnly (fun k => (r.lookup k).isSome) x && x.eval r == 0
  | _ => false

private theorem dead_sound {r regs : Store} {e : Expr} (h : Knows r regs)
    (ok : dead r e) : e.eval regs = 0 := by
  unfold dead at ok
  split at ok <;> simp at ok
  simp [Expr.eval, ← Ending.eval_eq_on_reads h ok.1, ok.2, truth]

private def follow (g : Goal) (need : Option Nat) (rec : Cursor → List Cursor → Store → Bool)
    (c : Cursor) (ks : List Cursor) (r : Store) : Op → Bool
  | .nar .. | .event .. | .syscom .. => rec ⟨c.scene,c.pc+1⟩ ks r
  | .set k e => rec ⟨c.scene,c.pc+1⟩ ks (update r k e)
  | .go j => rec ⟨c.scene,j⟩ ks r
  | .call sc j => rec ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks) r
  | .ret => match ks with
    | [] => g.sites.isEmpty && levelOK g r && need.isNone
    | k :: tail => rec k tail r
  | .test e j =>
    let arm := fun b => rec ⟨c.scene,if b then c.pc+1 else j⟩ ks r
    if Ending.readsOnly (fun x => (r.lookup x).isSome) e then arm (e.eval r != 0)
    else if dead r e then arm false else arm true && arm false
  | _ => false

private def walk (p : Program) (g : Goal) : Nat → Option Nat → Cursor → List Cursor → Store → Bool
  | 0, _, _, _, _ => false
  | n+1, need, c, ks, r =>
    if g.sites.contains c then ks.isEmpty && levelOK g r && need.isNone
    else !g.barriers.contains c && (p.fetch c).any fun i => follow g need (walk p g n (pending p (some c) need)) c ks r i.op

private theorem walk_sound {p : Program} {g : Goal} {n : Nat} {need : Option Nat} {c : Cursor}
    {ks base : List Cursor} {r : Store} {s : State}
    (ok : walk p g n need c ks r) (cur : s.cursor = some c) (stack : s.stack = ks ++ base)
    (caller : g.sites = [] → base ≠ []) (h : Knows r s.regs) :
    ∃ t, Auto p g.barriers need s t ∧ g.Ends base t := by
  induction n generalizing s c ks r need with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · rename_i hit
      simp at ok hit
      obtain ⟨⟨empty,lv⟩,rfl⟩ := ok
      exact ⟨s,.done _,by simp [stack,empty,List.ne_nil_of_mem hit]; exact ⟨c,hit,cur⟩,level_sound h lv⟩
    obtain ⟨notHit,ok⟩ := Bool.and_eq_true_iff.mp ok
    have clear : s.cursor.all (· ∉ g.barriers) := by simpa [cur] using notHit
    cases fetch : p.fetch c <;> simp [fetch] at ok
    rename_i i
    have go {d us v} (pass : walk p g n (pending p (some c) need) d us v) (t : State)
        (step : transition p s .advance = some t) (pos : t.cursor = some d)
        (stk : t.stack = us ++ base) (reg : Knows v t.regs) : ∃ u, Auto p g.barriers need s u ∧ g.Ends base u := by
      obtain ⟨u,a,b⟩ := ih pass pos stk reg
      exact ⟨u,.more clear step (by rw [cur]; exact a),b⟩
    cases op : i.op <;> simp [op,follow] at ok
    case ret =>
      cases ks with
      | cons k tail =>
        exact go ok {s with cursor := some k,stack := tail ++ base}
          (by simp [transition,cur,fetch,op,execute,stack]) rfl rfl h
      | nil =>
        simp at ok
        obtain ⟨⟨empty,lv⟩,rfl⟩ := ok
        obtain ⟨k,tail,hb⟩ := List.exists_cons_of_ne_nil (caller empty)
        exact ⟨{s with cursor := some k,stack := tail},
          .more clear (by simp [transition,cur,fetch,op,execute,stack,hb]) (.done _),
          by simp [empty,hb],level_sound h lv⟩
    case test e j =>
      let d := Cursor.mk c.scene (if e.eval s.regs = 0 then j else c.pc+1)
      have pass : walk p g n (pending p (some c) need) d ks r := by
        split at ok
        · rename_i bound
          rw [Ending.eval_eq_on_reads h bound] at ok
          exact ok
        · split at ok
          · rename_i failed
            simpa [d,dead_sound h failed] using ok
          · unfold d
            split <;> simp [ok]
      exact go pass {s with cursor := some d}
        (by simp [transition,cur,fetch,op,execute,d]; split <;> simp [*]) rfl stack h
    all_goals
      have step : ∃ t, transition p s .advance = some t ∧
          ∃ d us v, walk p g n (pending p (some c) need) d us v ∧ t.cursor = some d ∧ t.stack = us ++ base ∧ Knows v t.regs := by
        simp [transition,cur,fetch,op,execute,stack]
        first | exact ⟨_,_,_,ok,rfl,rfl,h⟩ | exact ⟨_,_,_,ok,rfl,rfl,updated h _ _⟩
      obtain ⟨t,a,d,us,v,b,x,y,z⟩ := step
      exact go b t a x y z

def Reaches (p : Program) (s : State) (pick : Option Nat) (g : Goal) :=
  ∃ u t, (match pick with
      | none => u = s
      | some i => transition p s (.choose i) = some u) ∧ Auto p g.barriers g.asset u t ∧ g.Ends s.stack t

-- Bound the certificate by the size of the source scene. A longer path,
-- an unhandled opcode or a cycle fails closed, never yielding a witness.
def check (p : Program) (c : Cursor) (pick : Option Nat) (r : Store) (g : Goal) :=
  let n := ((p.sceneList.find? (·.id == c.scene)).map (·.stream.extent)).getD 0 + 1
  match pick with
  | none => walk p g n g.asset c [] r
  | some i => match (p.fetch c).map Instr.op with
    | some (.menu dst opts) => i < opts.size &&
        walk p g n g.asset ⟨c.scene,c.pc+1⟩ [] (update r dst (.lit i))
    | _ => false

theorem check_sound {p : Program} {c : Cursor} {pick : Option Nat} {r : Store} {g : Goal}
    (ok : check p c pick r g) {s : State} (cur : s.cursor = some c)
    (h : Knows r s.regs) (caller : g.sites = [] → s.stack ≠ []) : Reaches p s pick g := by
  cases pick with
  | none =>
    obtain ⟨t,a,b⟩ := walk_sound (ks := []) ok cur rfl caller h
    exact ⟨s,t,rfl,a,b⟩
  | some i =>
    cases fetch : p.fetch c <;> simp [check,fetch] at ok
    rename_i ins
    cases op : ins.op <;> simp [op] at ok
    rename_i k opts
    let u := {s with cursor := some ⟨c.scene,c.pc+1⟩, regs := s.regs.write k i}
    obtain ⟨t,a,b⟩ := walk_sound (s := u) ok.2 rfl rfl caller (updated h k (.lit i))
    exact ⟨u,t,by simp [transition,cur,fetch,op,execute,guard,ok.1,u],a,b⟩

def rows : List Slot → List Store
  | [] => [[]]
  | k :: ks => (rows ks).flatMap fun r => [(k,0) :: r,(k,1) :: r]

def Binary (ks : List Slot) (regs : Store) :=
  ∀ k ∈ ks, regs.read k = 0 ∨ regs.read k = 1

def image (ks : List Slot) (regs : Store) : Store := ks.map fun k => (k,regs.read k)

theorem image_mem {ks : List Slot} {regs : Store} (h : Binary ks regs) :
    image ks regs ∈ rows ks := by
  induction ks with
  | nil => simp [image,rows]
  | cons k ks ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (fun x hx => h x (by simp [hx])),?_⟩
    simpa [image] using h k (by simp)

theorem image_read {ks : List Slot} {k : Slot} (mem : k ∈ ks) (regs : Store) :
    (image ks regs).read k = regs.read k := by
  induction ks with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : k = x
    · simp [image, Store.read, eq]
    · simpa [image, Store.read, List.lookup_cons, beq_false_of_ne eq] using ih (by simpa [eq] using mem)

theorem known_image (ks : List Slot) (regs : Store) : Knows (image ks regs) regs := by
  intro k hit
  simp [image] at hit
  obtain ⟨_,_,mem,rfl,_⟩ := hit
  exact image_read mem regs

def visited (regs : Store) (ks : List Slot) := ks.all (fun k => regs.read k == 1)

private theorem visited_image {ks sub : List Slot} (h : ∀ k ∈ sub, k ∈ ks) (regs : Store) :
    visited (image ks regs) sub = visited regs sub := by
  apply Bool.eq_iff_iff.mpr
  simp only [visited, List.all_eq_true]
  exact forall_congr' fun k => forall_congr' fun mem => by rw [image_read (h k mem)]

/-- A retry passes through the exhaustion guard too. A completely
exhausted inventory cannot be presented as a continuing search. -/
def search (p : Program) (src pos : Cursor) (flags : List Slot) (exits : List Cursor)
    (retry : Option (Nat × List Slot × Cursor)) :=
  !exits.isEmpty && !exits.contains pos && (rows flags).all fun r =>
    let dest := if visited r flags then exits else [pos]
    match retry with
    | none => check p src none r ⟨dest,[],exits,none⟩
    | some (i,sub,fwd) => sub.all flags.contains && fwd != pos &&
        check p pos (some i) r ⟨if visited r sub then dest else [fwd],[],exits,none⟩

theorem search_sound {p : Program} {src pos : Cursor} {flags exits retry}
    (ok : search p src pos flags exits retry) {s : State}
    (cur : s.cursor = some (if retry.isSome then pos else src)) (bits : Binary flags s.regs) :
    let dest := if visited s.regs flags then exits else [pos]
    match retry with
    | none => Reaches p s none ⟨dest,[],exits,none⟩
    | some (i,sub,fwd) => Reaches p s (some i) ⟨if visited s.regs sub then dest else [fwd],[],exits,none⟩ := by
  simp only [search, Bool.and_eq_true, List.all_eq_true] at ok
  have row := ok.2 _ (image_mem bits)
  rw [visited_image (fun _ h => h)] at row
  cases retry with
  | none => exact check_sound row cur (known_image _ _) (by split <;> simp_all)
  | some pair =>
    obtain ⟨i,sub,fwd⟩ := pair
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff] at row
    rw [visited_image row.1.1] at row
    exact check_sound row.2 cur (known_image _ _) (by repeat' split <;> simp_all)

def isMenu (p : Program) (c : Cursor) :=
  (p.fetch c).any fun i => i.op matches .menu ..

def direct (p : Program) (src : Cursor) (pick : Option Nat) (dst : Cursor) :=
  isMenu p dst && check p src pick [] ⟨[dst],[],[],none⟩

theorem direct_sound {p : Program} {src dst : Cursor} {pick}
    (ok : direct p src pick dst) {s : State} (cur : s.cursor = some src) :
    isMenu p dst ∧ Reaches p s pick ⟨[dst],[],[],none⟩ :=
  ⟨(Bool.and_eq_true_iff.mp ok).1,check_sound (Bool.and_eq_true_iff.mp ok).2 cur
    (by simp [Knows]) (by simp)⟩

-- The previous-detour marker is a precondition at the original menu only.
-- The reduced menu itself must rejoin for arbitrary register contents.
def reduced (p : Program) (src : Cursor) (i : Nat) (dst join : Cursor) (fresh : List Slot) :=
  let r := image fresh []
  check p src (some i) r ⟨[dst],[],[join],none⟩ &&
    (dst == join || (match (p.fetch dst).map Instr.op with
      | some (.menu _ opts) => opts.size == 2 && (List.range opts.size).all fun j =>
          check p dst (some j) [] ⟨[join],[],[],none⟩
      | _ => false))

theorem reduced_sound {p : Program} {src dst join : Cursor} {i fresh}
    (ok : reduced p src i dst join fresh) {s : State} (cur : s.cursor = some src)
    (zero : ∀ k ∈ fresh, s.regs.read k = 0) :
    Reaches p s (some i) ⟨[dst],[],[join],none⟩ ∧
    (dst ≠ join → ∀ t : State, t.cursor = some dst → ∀ j < 2,
      Reaches p t (some j) ⟨[join],[],[],none⟩) := by
  have eq : image fresh [] = image fresh s.regs := List.map_congr_left fun k mem => by
    simp [zero k mem, show Store.read [] k = 0 from rfl]
  simp only [reduced,eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  refine ⟨check_sound ok.1 cur (known_image _ _) (by simp),?_⟩
  intro ne t pos j hj
  have detour := ok.2.resolve_left ne
  split at detour <;> simp at detour
  exact check_sound (detour.2 j (by simpa [detour.1] using hj)) pos (by simp [Knows]) (by simp)

private def skillGoal (pos : Cursor) (k : Slot) (v : Int) : Goal :=
  if v == 2 then ⟨[pos],[(k,2)],[],none⟩ else ⟨[],[(k,v+1)],[],none⟩

-- The level-one location split tests both 0 and 1 explicitly.
def night : Slot := ⟨.f,502⟩

def locationSplit (k : Slot) (v : Int) := k == ⟨.f,101⟩ && v == 1

def master (p : Program) (pos : Cursor) (i : Nat) (k : Slot) :=
  [0,1,2].all fun v =>
    if locationSplit k v then
      [0,1].all fun b => check p pos (some i) [(k,v),(night,b)] (skillGoal pos k v)
    else check p pos (some i) [(k,v)] (skillGoal pos k v)

theorem master_sound {p : Program} {pos : Cursor} {i k}
    (ok : master p pos i k) {s : State} (cur : s.cursor = some pos) (caller : s.stack ≠ [])
    (lv : s.regs.read k ∈ [0,1,2])
    (bit : locationSplit k (s.regs.read k) → s.regs.read night ∈ [0,1]) :
    Reaches p s (some i) (if s.regs.read k == 2 then ⟨[pos],[(k,2)],[],none⟩
      else ⟨[],[(k,s.regs.read k + 1)],[],none⟩) := by
  simp only [master,List.all_eq_true] at ok
  have row := ok _ lv
  split at row
  · rename_i splitLoc
    exact check_sound (List.all_eq_true.mp row _ (bit splitLoc)) cur (known_image [k,night] s.regs) (fun _ => caller)
  exact check_sound row cur (known_image [k] s.regs) (fun _ => caller)

/-- A marked detour is available only before the other detour was taken.
Check the bypass as well as both answers in the fresh submenu. -/
def marked (p : Program) (src : Cursor) (i : Nat) (dst join : Cursor) (k : Slot) :=
  reduced p src i dst join [k] && check p src (some i) [(k,1)] ⟨[join],[],[dst],none⟩

theorem marked_sound {p : Program} {src dst join : Cursor} {i k}
    (ok : marked p src i dst join k) {s : State} (cur : s.cursor = some src)
    (bit : s.regs.read k = 0 ∨ s.regs.read k = 1) :
    Reaches p s (some i) (if s.regs.read k == 1 then ⟨[join],[],[dst],none⟩ else ⟨[dst],[],[join],none⟩) ∧
    (dst ≠ join → ∀ t : State, t.cursor = some dst → ∀ j < 2,
      Reaches p t (some j) ⟨[join],[],[],none⟩) := by
  obtain ⟨fresh,bypass⟩ := Bool.and_eq_true_iff.mp ok
  have both := reduced_sound fresh (s := {s with regs := []}) cur (by simp [Store.read])
  refine ⟨?_,both.2⟩
  rcases bit with zero | one
  · simpa [zero] using (reduced_sound fresh cur (by simp [zero])).1
  · have h := known_image [k] s.regs
    simp [image,one] at h
    simpa [one] using check_sound bypass cur h (by simp)

end Clannad.MenuPath
