import Clannad.SkipBypass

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

def collect (p : Program) (g : Graph) (q : Spec) (c : Cursor) : Option (List Point) := do
  let goals := #[g.vertex c]
  let live := predecessors g goals
  guard (q.watch.all (shape p) && mask g goals live)
  let fuel := if q.watch.length ≥ 4 then 400000
    else if q.keys.length ≥ 3 || q.watch.length ≥ 2 then 110000 else 42000
  walk g q live (g.vertex c) fuel (roots g p q) {} []

theorem collect_sound {p g q c rows s m} (vm : layout p g)
    (ok : collect p g q c = some rows) (pre : Prefix p s m) (pos : s.cursor = some c) :
    ∃ x ∈ rows, RouteExclusion.Agree x.vs s.regs ∧ HistoryOK q x.history m.current ∧
      x.stack = s.stack.map g.vertex := by
  obtain ⟨e,he,r,n,h⟩ := pre
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Bool.and_eq_true] at ok
  obtain ⟨_,⟨sh,maskOK⟩,w⟩ := ok
  obtain ⟨_,P,base,cl⟩ := closed w
  let live := predecessors g #[g.vertex c]
  have inv : (∃ x, P x ∧ Models g q x s m.current x.seen) ∨ Dead g live s := by
    clear pos
    generalize m.current = xs at h ⊢
    induction h with
    | nil => exact .inl ⟨_,base _ (List.mem_map.mpr ⟨e,by simpa using he,rfl⟩),
        rfl,rfl,RouteExclusion.initial q.keys r,fun _ _ _ _ => rfl,rfl⟩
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

/-- Last-answer queries include both the positive prior and every
exclusion. Only the current history bank can be projected. -/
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
menus distinguish the F136 paths before writing F146 or F147. -/
def extra : Cursor → List Nat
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
  | ⟨424,8⟩ | ⟨6424,15⟩ | ⟨7400,223⟩ => [9,11,410,128,17]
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
  | ⟨6430,326⟩ => [610,830,829,833,831,826,827]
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
  | ⟨416,233⟩ | ⟨416,237⟩ | ⟨416,481⟩ => [204,6,7,5,3]
  | ⟨418,204⟩ | ⟨4418,182⟩ | ⟨4418,417⟩ | ⟨4418,493⟩ | ⟨5418,140⟩ | ⟨5418,218⟩ => [3,405]
  | ⟨419,7⟩ => [9,208,209,811]
  | ⟨1517,74⟩ => [145,128,11,9,20]
  | ⟨1516,347⟩ | ⟨1516,423⟩ => [136,145,146,147]
  | _ => []

def query (c : Cursor) (xs : List CardSite) : Spec :=
  let qs := unique (xs.flatMap asks)
  let prior := (qs.flatMap fun a => a.1.toList.flatMap keysFor).eraseDups
  {menu := "",causes := {},targets := [],watch := qs.map (watchAt c),
   keys := (extra c ++ prior ++ xs.flatMap fun z => keysFor z.site).eraseDups,priorKeys := prior}

private theorem matches_eq {c xs z s x a m} (hz : z ∈ xs) (pos : s.cursor = some c)
    (agr : RouteExclusion.Agree x.vs s.regs) (hist : HistoryOK (query c xs) x.history m.current)
    (exactSite : known c x z.site && !z.fromSave) :
    z.matches (view c x) a {current := x.history} = z.matches s a m := by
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
  simp at exactSite
  unfold CardSite.matches
  rw [exactObs pos agr exactSite.1,ex,exactSite.2]
  cases h : z.prior
  · rfl
  · rename_i os
    have eq := same os z.skipped (by simp [asks,h])
    exact congrArg (fun b => z.site.matches s a && allowsHistory z.excludedChoices m && b) eq

abbrev Rows := List (Store × MenuVisits × List Nat)

def samples (p : Program) (g : Graph) (idx : CardIndex) (c : Cursor) : Option Rows := do
  let xs := (← idx[c]?).toList
  let rows ← collect p g (query c xs) c
  guard (rows.all fun x => xs.all fun z => known c x z.site && !z.fromSave)
  return rows.map fun x => (x.vs,x.history,x.stack)

theorem samples_sound {p g idx c rows s m} (vm : layout p g)
    (ok : samples p g idx c = some rows) (pre : Prefix p s m) (pos : s.cursor = some c) (a : Action) :
    ∃ r ∈ rows, RouteExclusion.Agree r.1 s.regs ∧
      layers idx {cursor := some c,regs := r.1} a {current := r.2.1} = layers idx s a m ∧
      r.2.2 = s.stack.map g.vertex := by
  simp only [samples,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨xs,h,ys,all,_,ready,rfl⟩ := ok
  obtain ⟨x,hx,agr,hist,top⟩ := collect_sound vm all pre pos
  refine ⟨(x.vs,x.history,x.stack),List.mem_map.mpr ⟨x,hx,rfl⟩,agr,?_,top⟩
  have eq : xs.toList.filter (·.matches (view c x) a {current := x.history}) =
      xs.toList.filter (·.matches s a m) :=
    List.filter_congr fun z hz => matches_eq hz pos agr hist (List.all_eq_true.mp (List.all_eq_true.mp ready x hx) z hz)
  simp only [layers,pos,h,view] at eq ⊢
  simp [eq]

private def showRows (idx : CardIndex) (c : Cursor) (rs : Rows) (a : Action) :=
  rs.map fun (vs,xs,t) => (t,vs,layers idx {cursor := some c,regs := vs} a {current := xs})

private def cache (idx : CardIndex) (c : Cursor) (rs : Rows) :=
  let forward := showRows idx c rs .advance
  fun a => if a == .advance then forward else showRows idx c rs a

/-- At a source, match both the immediate and enclosing return sites.
In transit the caller is unrestricted. Vertex collisions only add rows. -/
abbrev Display (p : Program) (idx : CardIndex) (c : Cursor) := {rows : Action → Option (List Cursor) → List (Store × List (List String)) //
  ∀ {s m}, Prefix p s m → s.cursor = some c → ∀ a caller, caller.all (· == s.stack.take 2) →
    ∃ vs, (vs,layers idx s a m) ∈ rows a caller ∧ RouteExclusion.Agree vs s.regs}

abbrev Index (p : Program) (idx : CardIndex) := Std.DHashMap Cursor (Display p idx)

private def checkedIndex (p : Program) (g : Graph) (idx : CardIndex) (vm : layout p g) : Index p idx := Id.run do
  let mut out : Index p idx := ∅
  for (c,xs) in idx do
    unless !(extra c).isEmpty || xs.any (fun z => z.prior.isSome || z.site.scope.isSome || z.excludedChoices.size > 0) do continue
    match ok : samples p g idx c with
    | none => pure ()
    | some rs =>
      let cached := cache idx c rs
      out := out.insert c ⟨fun a caller =>
        ((cached a).filter fun row =>
          caller.all (fun top => top.map g.vertex == row.1.take 2)).map Prod.snd,by
        intro s m pre pos a caller valid
        obtain ⟨⟨vs,h,t⟩,mem,agr,eq,top⟩ := samples_sound vm ok pre pos a
        refine ⟨vs,?_,agr⟩
        have e : cached a = showRows idx c rs a := by
          cases a <;> rfl
        simp only [e]
        refine List.mem_map.mpr ⟨(t,vs,layers idx s a m),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · exact List.mem_map.mpr ⟨(vs,h,t),mem,by simp [eq]⟩
        · change t = _ at top
          cases caller <;> simp_all only [Option.all,beq_iff_eq,top,List.map_take]⟩
  return out

/-- Reuse a packed graph only after validating it against the supplied VM.
A bytecode mutation may require a fresh layout. -/
def build (p : Program) (g : Graph) (idx : CardIndex) : Index p idx :=
  if h : layout p g then checkedIndex p g idx h else
    let fresh := buildGraph p #[]
    if h : layout p fresh then checkedIndex p fresh idx h else ∅

end Clannad.EdgeDisplay
