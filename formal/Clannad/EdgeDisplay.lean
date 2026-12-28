import Clannad.SkipBypass
import Clannad.SchoolArchive

namespace Clannad.EdgeDisplay
open Verify SkipBypass EventNecessity Solver

/-- A single run with the real current-run choice history. The other
history banks are unrestricted. -/
def Prefix (p : Program) (s : State) (m : Choices) :=
  ∃ e ∈ p.entries, ∃ (r : Store) (names : NameMode),
    Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} m.current s

theorem Prefix.step {p s m a t} (h : Prefix p s m) (inside : s.cursor.isSome)
    (step : transition p s a = some t) (stay : t.cursor.isSome) :
    Prefix p t (recordChoice p m s a) := by
  obtain ⟨e,he,r,n,h⟩ := h
  refine ⟨e,he,r,n,?_⟩
  have run := Run.snoc h inside step stay
  cases pos : s.cursor <;> simp [pos] at inside
  cases a <;> simp only [recordChoice,pos] <;> try exact run
  · split <;> first | exact run | split <;> exact run
  · simp [transition,pos,Option.bind_eq_some] at step
    obtain ⟨i,_,h⟩ := step
    cases op : i.op <;> simp [op,execute] at h

private def checkpoint (g : Graph) (x : Point) : Bool :=
  (g.pred[x.pc]?.getD []).length > 1

/-- Collect projections at one vertex. A repeated prefix can be dropped only
after all of its successors have been scheduled. -/
private def walk (g : Graph) (q : Spec) (live : Array Bool) (goal : Nat) :
    Nat → List Point → Table → List Point → Option (List Point)
  | 0, _, _, _ => none
  | _+1, [], _, out => some out
  | n+1, x::xs, seen, out =>
    if !active g live x || (checkpoint g x && seen.contains x) then walk g q live goal n xs seen out
    else if !safe g q x then none
    else walk g q live goal n (expand g q x ++ xs) (if checkpoint g x then seen.insert x else seen)
      (if x.pc == goal then x::out else out)

private theorem closed {g q live goal n todo seen out rows}
    (ok : walk g q live goal n todo seen out = some rows) :
    (∀ x ∈ out, x ∈ rows) ∧ ∃ P : Point → Prop, (∀ x ∈ todo, P x) ∧
      ∀ x, P x → x ∈ seen ∨ active g live x = false ∨
        (safe g q x = true ∧ (x.pc = goal → x ∈ rows) ∧ ∀ y ∈ expand g q x, P y) := by
  induction n generalizing todo seen out with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => cases ok; exact ⟨by simp,fun _ => False,by simp,by simp⟩
    | cons x xs =>
      rw [walk] at ok
      split at ok
      · rename_i skip
        obtain ⟨sub,P,base,step⟩ := ih ok
        refine ⟨sub,fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (base y),?_⟩
        rintro y (rfl|h)
        · simp [← Std.HashSet.mem_iff_contains] at skip
          exact skip.elim (fun a => .inr (.inl a)) (fun h => .inl h.2)
        · exact (step y h).imp_right fun r => r.imp_right fun d =>
            ⟨d.1,d.2.1,fun z hz => .inr (d.2.2 z hz)⟩
      split at ok <;> try contradiction
      rename_i good
      obtain ⟨sub,P,base,step⟩ := ih ok
      simp only [List.mem_append] at base
      refine ⟨fun y hy => sub y (by split <;> simp [hy]),fun y => y = x ∨ P y,
        fun y hy => (List.mem_cons.mp hy).imp_right (fun a => base y (.inr a)),?_⟩
      have here := And.intro (show safe g q x = true by simpa using good)
        (And.intro (show x.pc = goal → x ∈ rows from fun h => sub x (by simp [h]))
          (show ∀ y ∈ expand g q x, y = x ∨ P y from fun y hy => .inr (base y (.inl hy))))
      rintro y (rfl|h)
      · exact .inr (.inr here)
      obtain mem|rest := step y h
      · split at mem
        case isFalse => exact .inl mem
        rcases Std.HashSet.mem_insert.mp mem with eq|old
        · cases eq_of_beq eq; exact .inr (.inr here)
        exact .inl old
      exact .inr (rest.imp_right fun d => ⟨d.1,d.2.1,fun z hz => .inr (d.2.2 z hz)⟩)

def collectFrom (starts : List Point) (p : Program) (g : Graph) (q : Spec) (c : Cursor) : Option (List Point) := do
  let goals := #[g.vertex c]
  let live := predecessors g goals
  guard (q.watch.all (shape p) && mask g goals live)
  let fuel := if q.watch.length ≥ 4 then 400000
    else if q.keys.length ≥ 3 || q.watch.length ≥ 2 then 110000 else 42000
  walk g q live (g.vertex c) fuel starts {} []

theorem collectFrom_sound {starts p g q c rows s start xs} (vm : layout p g)
    (ok : collectFrom starts p g q c = some rows)
    (base : ∃ x ∈ starts, Models g q x start [] x.seen)
    (h : Run p start xs s) (pos : s.cursor = some c) :
    ∃ x ∈ rows, RouteExclusion.Agree x.vs s.regs ∧ HistoryOK q x.history xs ∧
      x.stack = s.stack.map g.vertex := by
  simp only [collectFrom,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Bool.and_eq_true] at ok
  obtain ⟨_,⟨sh,maskOK⟩,w⟩ := ok
  obtain ⟨_,P,init,cl⟩ := closed w
  let live := predecessors g #[g.vertex c]
  have inv : (∃ x, P x ∧ Models g q x s xs x.seen) ∨ Dead g live s := by
    clear pos
    induction h with
    | nil =>
      obtain ⟨x,hx,mx⟩ := base
      exact .inl ⟨x,init x hx,mx⟩
    | snoc _ inside step stay ih =>
      have dead := fun d => dead_step vm maskOK d inside step
      rcases ih with ⟨x,px,mx⟩|d
      · rcases cl x px with no|off|⟨safe,_,next⟩
        · simp at no
        · exact .inr (dead (inactive mx off))
        obtain ⟨y,hy,my⟩ := move vm sh mx safe inside step stay
        exact .inl ⟨y,hy.elim (fun eq => eq.symm ▸ px) (next y),my.1,my.2.1,my.2.2.1,my.2.2.2.1,rfl⟩
      exact .inr (dead d)
  have hot := fun d => onGoal maskOK (by simp : g.vertex c ∈ #[g.vertex c]) d pos
  rcases inv with ⟨x,px,mx⟩|d
  · rcases cl x px with no|off|good
    · simp at no
    · exact (hot (inactive mx off)).elim
    exact ⟨x,good.2.1 (by simpa [pos] using mx.1),mx.2.2.1,mx.2.2.2.1,mx.2.1⟩
  exact (hot d).elim

def collect (p : Program) (g : Graph) (q : Spec) (c : Cursor) :=
  collectFrom (roots g p q) p g q c

theorem collect_sound {p g q c rows s m} (vm : layout p g)
    (ok : collect p g q c = some rows) (pre : Prefix p s m) (pos : s.cursor = some c) :
    ∃ x ∈ rows, RouteExclusion.Agree x.vs s.regs ∧ HistoryOK q x.history m.current ∧
      x.stack = s.stack.map g.vertex := by
  obtain ⟨e,he,r,n,h⟩ := pre
  exact collectFrom_sound vm ok ⟨_,List.mem_map.mpr ⟨e,by simpa using he,rfl⟩,
    rfl,rfl,RouteExclusion.initial q.keys r,fun _ _ _ _ => rfl,rfl⟩ h pos

/-- Last-answer queries include both the positive prior and every
exclusion. Each bank uses the same observation queries. -/
private def asks (z : CardSite) :=
  (z.prior.toList.map (·,z.skipped)) ++ z.excludedChoices.toList.map (·,false)

/-- The inert history watcher must be attached to a menu even when
the card displaying its answer sits on a return or an assignment. -/
private def watchAt (c : Cursor) (a : Array Observation × Bool) : CardSite :=
  {id := "",site := {cursor := (a.1[0]?.map (·.cursor)).getD c,action := some .interrupt},
   prior := some a.1,skipped := a.2}

private def unique {α} [DecidableEq α] (xs : List α) : List α :=
  xs.foldr (fun a ys => if ys.contains a then ys else a::ys) []

private theorem unique_mem {α} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    change x ∈ (if (unique ys).contains y then unique ys else y :: unique ys) ↔ _
    split
    · rename_i h
      have h := List.contains_iff_mem.mp h
      simp only [List.mem_cons,← ih]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

/-- Extra F slots for guards downstream of a display. These are projection
hints only. Every value is derived from entry prefixes, including the
caller selectors in the shared scenes 7100 and 7600.
F9/F11 select the April path, F20 and F128 control entry to Fuko's
route, and F145 latches the result of the final test. The preceding
menus distinguish the F136 paths before writing F146 or F147.
Keep the Fujibayashi answer with F308–314, the April path selectors
with the ordered choice history, and the roster bits at shared panels. -/
def extra : Cursor → List Nat
  | ⟨3507,241⟩ => [307,308,309,310,311,312,313,314,512,513,321]
  | ⟨425,176⟩ => [213,214,218,215,9]
  | ⟨423,2⟩ => [11,9,320,213,214,215,610,612,305,10]
  | ⟨423,44⟩ => [320,301,1089]
  | ⟨5423,249⟩ => [209,214,2,9,11,213,215,410]
  | ⟨424,314⟩ => [214,215,218,11,213,9]
  | ⟨6426,218⟩ => [19,20,136,17,18,11,9,837]
  | ⟨7400,122⟩ => [306,305,11,9,410,320,17]
  | ⟨7400,227⟩ => [2,11,410,128,9,17]
  | ⟨2511,383⟩ => [1,216,218,215,11,9,213,214]
  | ⟨6430,1140⟩ => [829,830,610,19,837]
  | ⟨6430,603⟩ | ⟨6430,861⟩ | ⟨6430,1818⟩ | ⟨6430,1539⟩ => [19,29,837]
  | ⟨6428,158⟩ => [822]
  | ⟨6428,259⟩ => [203,204]
  | ⟨6729,169⟩ => [24]
  | ⟨4419,14⟩ => [3,400,401,402,404]
  | ⟨6802,2588⟩ => [14,45]
  | ⟨1428,1091⟩ => [111,112,113,110,121,128,11,9,410]
  -- Keep the restored F29 and its companion flags through the long
  -- automatic path after the joint F615/F29 test.
  | ⟨6800,7485⟩ => [29]
  | ⟨6800,4356⟩ | ⟨6800,4369⟩ => [9,11,410,610,612,320,214,215,213]
  | ⟨6800,7370⟩ | ⟨6800,7372⟩ => [9,11,410]
  | ⟨6800,7375⟩ => [9,11,410,213,214,215]
  | ⟨6428,803⟩ => [3,300,210,9,11]
  | ⟨7400,359⟩ => [11,410,128,9,17,208,218]
  | ⟨1004,3⟩ => [9,11,410,213,214,215,320,128,132,106,110,121]
  | ⟨4421,557⟩ => [410,11,9]
  -- Live-in slices for intervening tests and prior menu guards. F213–215
  -- distinguish consecutive days, F320 selects the transfer through 7600,
  -- and F610 distinguishes the 7100 detour before the Kotomi questions.
  | ⟨415,214⟩ | ⟨415,373⟩ => [1109,1110]
  | ⟨416,177⟩ => [201,204,401,400,3,1,803,200]
  | ⟨416,190⟩ => [201,204,1109,1110]
  | ⟨417,99⟩ => [203,205,301,206,207,225,3,201,204]
  | ⟨418,168⟩ => [130,404]
  | ⟨419,107⟩ | ⟨419,199⟩ => [405,403,3,300,9]
  | ⟨419,129⟩ => [1110,1090,211]
  | ⟨420,8⟩ => [9]
  | ⟨421,80⟩ => [11,410,213,610]
  | ⟨421,107⟩ | ⟨2421,137⟩ | ⟨2421,309⟩ => [11,213,10,610,9]
  | ⟨421,151⟩ => [213,501,500,1110,503,11,9,610]
  | ⟨421,187⟩ => [501,500]
  | ⟨422,51⟩ => [214,213,11]
  | ⟨422,103⟩ => [11,410,214,9,610,500,501,10,212,213,503]
  | ⟨423,302⟩ | ⟨6423,461⟩ => [815,812,818,11,410,320,9]
  | ⟨424,8⟩ | ⟨6424,15⟩ | ⟨7400,223⟩ => [9,11,410,128,17,2]
  | ⟨424,66⟩ => [213,214,11,410,813]
  | ⟨425,2⟩ => [838,839,8,843]
  | ⟨425,73⟩ => [9,11,410,320,213,214,215,838,819]
  | ⟨425,80⟩ => [838,320]
  | ⟨425,724⟩ => [8,839,844]
  | ⟨426,217⟩ => [9,11,410,128,17,314,512,513]
  | ⟨426,228⟩ => [314,512,513]
  | ⟨429,259⟩ => [845,846,847,848,849,850,851]
  | ⟨1003,24⟩ => [410,11,132,106,110,214,213,9,320,128]
  | ⟨1004,574⟩ => [218,214,208,16]
  | ⟨1422,83⟩ => [11,410,214,814,128,213,215,320]
  | ⟨1430,539⟩ => [105,124,125,136,139]
  | ⟨2417,23⟩ => [203,205,301,206,207]
  | ⟨2418,55⟩ | ⟨2418,175⟩ | ⟨1418,30⟩ | ⟨1418,136⟩ => [3,300,210]
  | ⟨2418,271⟩ | ⟨2418,333⟩ | ⟨418,235⟩ | ⟨418,245⟩ | ⟨6418,265⟩ => [3,300,210,9]
  | ⟨2419,41⟩ => [811]
  | ⟨2422,113⟩ => [213,804,214,11]
  | ⟨2422,528⟩ => [11,410,214,814,128,213,215,320]
  | ⟨2424,234⟩ => [9,11,410,320,213,214,215,216,217,218]
  | ⟨2424,236⟩ => [216,217,218,410]
  | ⟨2506,483⟩ => [222,221]
  | ⟨3421,9⟩ | ⟨2421,10⟩ | ⟨2421,12⟩ | ⟨421,39⟩ => [410,9,213,11,610]
  | ⟨3424,541⟩ => [17,307,11,410,9]
  | ⟨4423,210⟩ => [9,11,410,320,215]
  | ⟨4504,9⟩ => [412]
  | ⟨4505,86⟩ => [414]
  | ⟨4508,136⟩ => [9,11,410,320,215,128,305,213,214,610]
  | ⟨4511,207⟩ => [415]
  | ⟨5422,15⟩ => [214,11,202]
  | ⟨5424,494⟩ => [509]
  | ⟨5430,883⟩ => [511,514,314,513,512,307,321]
  | ⟨5430,1237⟩ => [514,511,314]
  | ⟨6417,252⟩ => [203,808,3,807,301,809,205]
  | ⟨6418,230⟩ => [9,3,300,210]
  | ⟨6419,160⟩ => [1090,1096,1095,1094,1093]
  | ⟨6422,37⟩ => [11,410,202,203,208,3]
  | ⟨6422,445⟩ | ⟨422,102⟩ | ⟨5422,131⟩ | ⟨5422,276⟩ => [11,410,214]
  | ⟨6422,969⟩ | ⟨422,215⟩ | ⟨422,252⟩ | ⟨422,322⟩ => [814,320,11,410,214]
  | ⟨6425,428⟩ | ⟨425,83⟩ => [11,320,838]
  | ⟨6426,210⟩ => [128]
  | ⟨6426,493⟩ | ⟨6424,246⟩
  | ⟨1423,310⟩ | ⟨6423,193⟩ | ⟨423,36⟩ | ⟨423,120⟩ | ⟨424,12⟩ => [9,11,410,320,213,214,215]
  | ⟨6428,249⟩ => [825,824,823,822]
  | ⟨6428,1093⟩ => [500]
  | ⟨6428,1179⟩ => [21]
  | ⟨6428,1356⟩ => [22]
  | ⟨6429,3⟩ | ⟨6729,3⟩ | ⟨6429,4⟩ | ⟨6729,4⟩ | ⟨6427,3⟩ | ⟨6727,3⟩ => [410,11,17,18,27,9]
  | ⟨6430,326⟩ => [829,826,827,831,832,833,834,835]
  | ⟨6430,328⟩ => [610,830,829,833,831,826,827,832,17,18]
  | ⟨6430,1757⟩ => [836,837,18,17,826,828,831,833,834]
  | ⟨6444,152⟩ => [11,136,128,19,29]
  | ⟨6511,70⟩ => [32]
  | ⟨6728,24⟩ => [24,17,18,11]
  | ⟨6729,7⟩ => [17,18,27]
  | ⟨6800,5463⟩ => [35,36]
  | ⟨6802,2590⟩ => [14,45]
  | ⟨7500,416⟩ | ⟨7500,419⟩ | ⟨7500,422⟩ => [636,637]
  | ⟨7600,88⟩ => [410,9,213,11,610,612]
  | ⟨7600,_⟩ => [612]
  | ⟨7100,_⟩ => [610]
  | ⟨6444,182⟩ => [11]
  | ⟨6426,8⟩ => [20,128,136]
  | ⟨4420,259⟩ | ⟨421,2⟩ => [410,11,9]
  | ⟨1005,26⟩ | ⟨1005,41⟩ => [838,839,11]
  | ⟨417,449⟩ | ⟨417,462⟩ | ⟨417,464⟩ | ⟨4417,30⟩ | ⟨4417,152⟩ => [3,203,808]
  | ⟨417,710⟩ | ⟨417,756⟩ => [3]
  | ⟨3513,554⟩ | ⟨3425,166⟩ => [314,307,321]
  | ⟨417,168⟩ => [203,205,301,206,207,225]
  | ⟨4420,196⟩ | ⟨4420,223⟩ => [9,410,632]
  | ⟨3415,43⟩ => [801,802,803]
  | ⟨416,233⟩ => [204,6,7,5,3,0,1]
  | ⟨416,237⟩ | ⟨416,481⟩ => [204,6,7,5,3]
  | ⟨418,204⟩ | ⟨4418,182⟩ | ⟨4418,417⟩ | ⟨4418,493⟩ | ⟨5418,140⟩ | ⟨5418,218⟩ => [3,405]
  | ⟨419,7⟩ => [9,208,209,811,1089,210]
  | ⟨1517,74⟩ => [145,128,11,9,20]
  | ⟨1516,347⟩ | ⟨1516,423⟩ => [136,145,146,147]
  | _ => []

def query (c : Cursor) (xs : List CardSite) : Spec :=
  let qs := unique (xs.flatMap asks)
  let prior := (qs.flatMap fun a => a.1.toList.flatMap keysFor).eraseDups
  {menu := "",causes := {},targets := [],watch := qs.map (watchAt c),
   keys := (extra c ++ prior ++ xs.flatMap fun z => keysFor z.site).eraseDups,priorKeys := prior}

def archived (k : Slot) := k.bank == .f && SchoolArchive.pairs.any (·.1 == k.index)

/-- A real school prefix at the save and a run from the restored state.
Only the copied slots and the fresh skill slot used by the projection
are constrained. No assumptions on the subsequent branches or choices. -/
def Restored (p : Program) (s : State) (m : Choices) :=
  ∃ u h, ∃ r : State, Prefix p u h ∧ u.cursor = some ⟨6514,364⟩ ∧ m.loaded = some h.current ∧
    r.cursor = some ⟨6800,14⟩ ∧ r.stack = [] ∧ r.regs.read ⟨.f,615⟩ = 0 ∧
    (∀ k, archived k → r.regs.read k = u.regs.read k) ∧ Run p r m.current s

/-- The saved frontier premise follows from the same session that
produces the current observations, including after a declined overwrite. -/
theorem restored_of_session {p cards q s m es l c}
    (inv : SchoolArchive.Consistent p cards q s m es l)
    (pos : s.cursor = some c) (story : SchoolArchive.after c.scene)
    (past : c.scene = 6800 → 14 ≤ c.pc) : Prefix p s m ∧ Restored p s m := by
  obtain ⟨cur,r,xs,⟨u,h,f,w,pre,pc,_,_,rfl,rfl,_,_⟩,loaded,v,atV,stk,z,same,path,_⟩ :=
    SchoolArchive.after_sound inv pos story past
  refine ⟨cur.choices,u,h,v,pre.choices,pc,loaded,atV,stk,z,?_,path⟩
  rintro ⟨bank,j⟩ ok
  simp only [archived,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at ok
  obtain ⟨rfl,x,hx,rfl⟩ := ok
  exact same x hx

-- Two continuations of the same choice also test restored F29.
def needsSave (c : Cursor) (xs : List CardSite) :=
  xs.any (·.fromSave) || (c.scene == 6800 && [7486,7502].contains c.pc)

private def seed (g : Graph) (x : Point) : Point :=
  {pc := g.vertex ⟨6800,14⟩,vs := (⟨.f,615⟩,0)::x.vs.filter (archived ·.1)}

def project (p : Program) (g : Graph) (q : Spec) (c : Cursor) (save : Bool) :
    Option (List (Point × MenuVisits)) := do
  if !save then return (← collect p g q c).map (·,[])
  let school ← collect p g q ⟨6514,364⟩
  let batches ← (unique (school.map fun x => (seed g x,x.history))).mapM fun (start,h) => do
    return (← collectFrom [start] p g q c).map (·,h)
  return batches.flatten

private theorem batch {α β} {f : α → Option (List β)} {xs : List α} {ys x}
    (ok : xs.mapM f = some ys) (mem : x ∈ xs) : ∃ zs ∈ ys, f x = some zs := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,h,zs,hs,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨z,by simp,h⟩
    obtain ⟨w,hw,e⟩ := ih hs later
    exact ⟨w,by simp [hw],e⟩

theorem project_sound {p g q c save rows s m} (vm : layout p g)
    (ok : project p g q c save = some rows) (pre : Prefix p s m)
    (valid : save → Restored p s m) (pos : s.cursor = some c) :
    ∃ x ys, (x,ys) ∈ rows ∧ RouteExclusion.Agree x.vs s.regs ∧ HistoryOK q x.history m.current ∧
      x.stack = s.stack.map g.vertex ∧
      (save → ∃ zs, m.loaded = some zs ∧ HistoryOK q ys zs) := by
  cases save <;> simp [project,Option.bind_eq_some] at ok
  · obtain ⟨_,h,rfl⟩ := ok
    obtain ⟨x,hx,a,b,d⟩ := collect_sound vm h pre pos
    exact ⟨x,[],List.mem_map.mpr ⟨x,hx,rfl⟩,a,b,d,by simp⟩
  obtain ⟨school,h,bs,steps,rfl⟩ := ok
  obtain ⟨u,hist,r,schoolRun,atSave,loaded,atLoad,stack,zero,copy,run⟩ := valid rfl
  obtain ⟨x,hx,agr,prior,_⟩ := collect_sound vm h schoolRun atSave
  obtain ⟨zs,hz,e⟩ := batch steps (unique_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))
  simp [Option.bind_eq_some] at e
  obtain ⟨_,walked,rfl⟩ := e
  have initial : Models g q (seed g x) r [] [] := by
    refine ⟨by simp [seed,atLoad],by simp [seed,stack],?_,fun _ _ _ _ => rfl,rfl⟩
    intro k v hv
    simp only [seed,List.lookup_cons,Store.lookupFilter x.vs archived] at hv
    split at hv
    · simp_all
    split at hv <;> try contradiction
    exact (copy k (by assumption)).trans (agr _ _ hv)
  obtain ⟨y,hy,a,b,d⟩ := collectFrom_sound vm walked ⟨seed g x,by simp,initial⟩ run pos
  exact ⟨y,x.history,List.mem_flatten.mpr ⟨_,hz,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,a,b,d,
    fun _ => ⟨_,loaded,prior⟩⟩

private theorem matches_eq {c xs z s x a m ys} (hz : z ∈ xs) (pos : s.cursor = some c)
    (agr : RouteExclusion.Agree x.vs s.regs) (hist : HistoryOK (query c xs) x.history m.current)
    (loaded : needsSave c xs → ∃ zs, m.loaded = some zs ∧ HistoryOK (query c xs) ys zs)
    (exactSite : known c x z.site) :
    z.matches (view c x) a {current := x.history,loaded := some ys} = z.matches s a m := by
  have same : ∀ os b, (os,b) ∈ asks z → answer os b x.history = answer os b m.current := by
    intro os b h
    exact hist (watchAt c (os,b)) (List.mem_map.mpr ⟨(os,b),by
      simpa [unique_mem] using List.mem_flatMap.mpr (show ∃ y ∈ xs, (os,b) ∈ asks y from ⟨z,hz,h⟩),rfl⟩) _ rfl
  have ex : allowsHistory z.excludedChoices {current := x.history} = allowsHistory z.excludedChoices m := by
    apply Bool.eq_iff_iff.mpr; simp only [allowsHistory,Array.all_eq_true]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have eq := same z.excludedChoices[i] false (by simp [asks,Array.getElem_mem hi])
    unfold answer at eq
    cases l : lastVisit z.excludedChoices[i] x.history <;>
      cases r : lastVisit z.excludedChoices[i] m.current <;> simp [l,r] at eq ⊢ <;> try simp [eq]
    have iff := congrArg (· == false) eq
    simpa using fun (_ : z.excludedChoices[i] ≠ #[]) => Bool.eq_iff_iff.mp iff
  unfold CardSite.matches
  rw [exactObs pos agr exactSite]
  change (_ && allowsHistory z.excludedChoices {current := x.history} && _) = _
  rw [ex]
  cases h : z.prior
  · rfl
  · rename_i os
    have mem : (os,z.skipped) ∈ asks z := by simp [asks,h]
    by_cases save : z.fromSave
    · obtain ⟨zs,e,ok⟩ := loaded (by simp [needsSave,List.any_eq_true]; exact .inl ⟨z,hz,save⟩)
      have eq := ok (watchAt c (os,z.skipped)) (List.mem_map.mpr ⟨_,unique_mem.mpr
        (List.mem_flatMap.mpr ⟨z,hz,mem⟩),rfl⟩) _ rfl
      simp only [save,if_true,e]
      exact congrArg (fun b => z.site.matches s a && allowsHistory z.excludedChoices m && b) eq
    simp only [save,if_false]
    exact congrArg (fun b => z.site.matches s a && allowsHistory z.excludedChoices m && b) (same _ _ mem)

/-- A persistent equality can be split without assuming the flag binary.
Representatives are used only for display and the current VM test. -/
private def splitKey : Cursor → Option (Slot × Int)
  | ⟨2511,407⟩ => some (⟨.g,15⟩,1)
  | ⟨7100,1851⟩ => some (⟨.g,11⟩,0)
  | ⟨6802,2588⟩ => some (⟨.g,33⟩,0)
  | _ => none

private def respects (k : Slot) (n : Int) : Expr → Bool
  | .lit _ => true
  | .read r => r != k
  | .bin op a b => (op == .eq && a == .read k && b == .lit n) ||
      (respects k n a && respects k n b)

private theorem respects_eq {k n v} {r : Store} (same : (v == n) = (r.read k == n))
    {e} (h : respects k n e) : e.eval (r.write k v) = e.eval r := by
  induction e with
  | lit => rfl
  | read => simp [respects] at h; simp [Expr.eval,Store.read_write,h]
  | bin op a b l r =>
    simp [respects] at h
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩|⟨ha,hb⟩
    · simp [Expr.eval,Store.read_write,same]
    · simp only [Expr.eval,l ha,r hb]

private def variants (c : Cursor) (x : Point) : List Point :=
  match splitKey c with
  | none => [x]
  | some (k,n) => [n,n+1].map fun v => {x with vs := RouteExclusion.put x.vs k (some v)}

def testAt (p : Program) (c : Cursor) : Option Expr := do
  let .test e _ := (← p.fetch c).op | none
  return e

private def stable (c : Cursor) (e : Expr) :=
  (splitKey c).all fun (k,n) => respects k n e

private theorem variant {c x r} (agr : RouteExclusion.Agree x.vs r) :
    ∃ y ∈ variants c x, ∃ u, RouteExclusion.Agree y.vs u ∧
      ∀ e, stable c e → e.eval u = e.eval r := by
  unfold variants
  split
  · exact ⟨x,by simp,r,agr,by simp⟩
  · rename_i k n h
    let v := if r.read k == n then n else n+1
    have eq : (v == n) = (r.read k == n) := by
      apply Bool.eq_iff_iff.mpr
      unfold v
      split <;> simp_all <;> omega
    refine ⟨_,List.mem_map.mpr ⟨v,by unfold v; split <;> simp,rfl⟩,r.write k v,?_,?_⟩
    · exact RouteExclusion.put_sound (k := k) (v := some v) (x := v) agr (by simp)
    · intro e ok
      exact respects_eq eq (by simpa [stable,h] using ok)

structure Row where
  vs : Store
  model : Point
  saved : MenuVisits

def Row.mem (r : Row) : Choices := {current := r.model.history,loaded := some r.saved}

abbrev Rows := List Row

def requiresSave (idx : CardIndex) (c : Cursor) := needsSave c (idx[c]?.getD #[]).toList

def samples (p : Program) (g : Graph) (idx : CardIndex) (c : Cursor) : Option Rows := do
  let xs := (← idx[c]?).toList
  let rows ← project p g (query c xs) c (requiresSave idx c)
  let rs := rows.flatMap fun (x,ys) => (variants c x).map fun y => Row.mk x.vs y ys
  guard ((testAt p c).all (stable c) && xs.all (fun z =>
    z.site.scope.all (stable c ·.1) && z.site.branch.all (stable c ·.1)) &&
    rs.all fun r => xs.all fun z => known c r.model z.site)
  return rs

def accepts (p : Program) (c : Cursor) (vs : Store) (b : Option Bool) :=
  (testAt p c).all fun e => b.all fun t => (eval vs.lookup e).all fun v => (v != 0) == t

def Polarity (p : Program) (c : Cursor) (s : State) (b : Option Bool) :=
  ∀ e t, testAt p c = some e → b = some t → (e.eval s.regs != 0) = t

theorem samples_sound {p g idx c rows s m b} (vm : layout p g)
    (ok : samples p g idx c = some rows) (pre : Prefix p s m)
    (valid : requiresSave idx c → Restored p s m) (pos : s.cursor = some c) (a : Action)
    (pol : Polarity p c s b) :
    ∃ r ∈ rows, RouteExclusion.Agree r.vs s.regs ∧
      layers idx (view c r.model) a r.mem = layers idx s a m ∧
      r.model.stack = s.stack.map g.vertex ∧ accepts p c r.model.vs b := by
  simp only [samples,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨xs,h,ys,all,_,⟨⟨test,guards⟩,ready⟩,rfl⟩ := ok
  obtain ⟨x,zs,hx,agr,hist,top,loaded⟩ := project_sound vm all pre valid pos
  simp only [requiresSave,h,Option.getD_some] at loaded
  obtain ⟨y,hy,u,au,eq⟩ := variant (c := c) agr
  have mem : Row.mk x.vs y zs ∈ ys.flatMap (fun (x,ys) => (variants c x).map fun y => Row.mk x.vs y ys) :=
    List.mem_flatMap.mpr ⟨(x,zs),hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  have pair : y.history = x.history ∧ y.stack = x.stack := by
    unfold variants at hy
    split at hy <;> simp at hy
    · subst y; simp
    · rcases hy with rfl|rfl <;> simp
  refine ⟨_,mem,agr,?_,pair.2.trans top,?_⟩
  · have same : xs.toList.filter (·.matches (view c y) a (Row.mk x.vs y zs).mem) =
        xs.toList.filter (·.matches s a m) := by
      apply List.filter_congr
      intro z hz
      have e := matches_eq (s := {s with regs := u}) (a := a) (x := y) (m := m) hz pos au
        (by rw [pair.1]; exact hist) loaded (List.all_eq_true.mp (List.all_eq_true.mp ready _ mem) z hz)
      refine e.trans ?_
      have guardEq : ∀ f : Option (Expr × Bool), f.all (stable c ·.1) →
          f.all (fun (e,t) => (e.eval u != 0) == t) = f.all (fun (e,t) => (e.eval s.regs != 0) == t) := by
        rintro (_|⟨e,t⟩) good
        · rfl
        · simp [Option.all,eq e good]
      obtain ⟨scope,br⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp guards z hz)
      simp only [CardSite.matches,Observation.matches,guardEq _ br,guardEq _ scope]
    simp only [layers,pos,h,view] at same ⊢
    simp [same]
  · simp only [accepts]
    cases t : testAt p c with
    | none => rfl
    | some e =>
      cases b with
      | none => rfl
      | some b =>
        have good := eq e (by simpa [t,Option.all] using test)
        change (eval y.vs.lookup e).all _ = true
        cases v : eval y.vs.lookup e
        · rfl
        · simp [Option.all,← eval_sound au v,good,pol _ _ t rfl]

private def showRows (idx : CardIndex) (c : Cursor) (rs : Rows) (a : Action) :=
  rs.map fun r => ((r.model.stack,r.model.vs),r.vs,layers idx (view c r.model) a r.mem)

private def cache (idx : CardIndex) (c : Cursor) (rs : Rows) :=
  let forward := showRows idx c rs .advance
  fun a => if a == .advance then forward else showRows idx c rs a

/-- At a source, match both the immediate and enclosing return sites.
In transit the caller is unrestricted. Vertex collisions only add rows. -/
abbrev Display (p : Program) (idx : CardIndex) (c : Cursor) := {rows : Action → Option (List Cursor) → Option Bool → List (Store × List (List String)) //
  ∀ {s m}, Prefix p s m → (requiresSave idx c → Restored p s m) → s.cursor = some c → ∀ a caller b, Polarity p c s b → caller.all (· == s.stack.take 2) →
    ∃ vs, (vs,layers idx s a m) ∈ rows a caller b ∧ RouteExclusion.Agree vs s.regs}

abbrev Index (p : Program) (idx : CardIndex) := Std.DHashMap Cursor (Display p idx)

private def checkedIndex (p : Program) (g : Graph) (idx : CardIndex) (vm : layout p g) : Index p idx := Id.run do
  let mut out : Index p idx := ∅
  for (c,xs) in idx do
    unless (splitKey c).isSome || !(extra c).isEmpty || xs.any (fun z => z.prior.isSome || z.site.scope.isSome || z.excludedChoices.size > 0) do continue
    match ok : samples p g idx c with
    | none => continue
    | some rs =>
      let cached := cache idx c rs
      out := out.insert c ⟨fun a caller b =>
        ((cached a).filter fun row =>
          accepts p c row.1.2 b && caller.all (fun top => top.map g.vertex == row.1.1.take 2)).map Prod.snd,by
        intro s m pre restored pos a caller b pol valid
        obtain ⟨r,mem,agr,eq,top,pass⟩ := samples_sound vm ok pre restored pos a pol
        refine ⟨r.vs,?_,agr⟩
        have e : cached a = showRows idx c rs a := by
          cases a <;> rfl
        simp only [e]
        refine List.mem_map.mpr ⟨((r.model.stack,r.model.vs),r.vs,layers idx s a m),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · exact List.mem_map.mpr ⟨r,mem,by simp [eq]⟩
        · apply Bool.and_eq_true_iff.mpr
          refine ⟨pass,?_⟩
          cases caller <;> simp_all only [Option.all,beq_iff_eq,top,List.map_take]⟩
  return out

/-- Distinguish the opening narration from the next instruction, which
is also the destination of the subsequent loop back edges. -/
def graph (p : Program) := buildGraph p #[{cursor := ⟨6428,158⟩}]

/-- Reuse a packed graph only after validating it against the supplied VM.
A bytecode mutation may require a fresh layout. -/
def build (p : Program) (g : Graph) (idx : CardIndex) : Index p idx :=
  if h : layout p g then checkedIndex p g idx h else
    let fresh := graph p
    if h : layout p fresh then checkedIndex p fresh idx h else ∅

end Clannad.EdgeDisplay
