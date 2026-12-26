import Clannad.CardReplay

namespace Clannad.EdgeFlow

/-- Local feasibility. The title prefix and the provenance of the incoming
choice history remain separate replay obligations. -/
structure Segment where
  start : State
  mem : Choices
  acts : List Action
  stop : State
  deriving Inhabited

def direct (p : Program) (idx : CardIndex) (src dst : String) (w : Segment) :=
  Epoch.sameRun.permits w.acts &&
    mappedSegment p idx src dst w.start w.mem w.acts == some w.stop

theorem direct_sound {p idx src dst w} (ok : direct p idx src dst w) :
    Epoch.sameRun.permits w.acts ∧ DirectMapped p idx src dst w.start w.mem w.stop :=
  ⟨(Bool.and_eq_true _ _ |>.mp ok).1, mappedSegment_sound
    (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).2)⟩

def cross (p : Program) (src dst : CardSite) (w : Segment) :=
  Epoch.sameRun.permits w.acts && w.acts.head?.any (fun a => src.matches w.start a w.mem) &&
    (withHistory p w.start w.mem w.acts.dropLast).any fun (s,m) =>
      w.acts.getLast?.any fun a => dst.matches s a m && transition p s a == some w.stop

private theorem any_ok {α} {f : α → Bool} {o : Option α} : o.any f = true ↔ ∃ a, o = some a ∧ f a := by
  cases o <;> simp

theorem cross_sound {p src dst w} (ok : cross p src dst w) :
    Epoch.sameRun.permits w.acts ∧
    (∃ a, w.acts.head? = some a ∧ src.matches w.start a w.mem) ∧
    ∃ s m a, Recorded p w.start w.mem s m ∧ w.acts.getLast? = some a ∧
      dst.matches s a m ∧ transition p s a = some w.stop := by
  simp only [cross, Bool.and_eq_true, any_ok, Prod.exists, beq_iff_eq] at ok
  obtain ⟨⟨run,first⟩,s,m,h,a,last,hit,step⟩ := ok
  exact ⟨run,first,s,m,a,withHistory_sound h,last,hit,step⟩

/-- Untrusted search. Try comparison boundaries for the two observations. -/
private def seeds : Expr → List Store
  | .read r => [[(r,1)]]
  | .bin _ (.read r) (.lit v) => [v,v+1,v-1,1].eraseDups.map fun n => [(r,n)]
  | .bin _ l r =>
    let a := seeds l
    let b := seeds r
    (a ++ b ++ (a.take 8).flatMap fun s => (b.take 8).map (s ++ ·)).take 80
  | _ => []

private def stores (o : Observation) : List Store :=
  [o.scope,o.branch].foldl (fun xs g => match g with
    | none => xs
    | some (e,b) =>
      let ys := [] :: seeds e
      ((xs.flatMap fun x => ys.map (· ++ x)).filter fun r =>
        (e.eval r != 0) == b).take 12) [[]]

private def prior (m : Choices) (x : CardSite) : Choices := Id.run do
  let some os := x.prior | return m
  let mut h := if x.fromSave then m.loaded.getD [] else m.current
  if !x.skipped then
    for o in os do
      let some (.choose i) := o.action | continue
      h := ({cursor := some o.cursor, regs := (stores o).headD []},i) :: h
  return if x.fromSave then {m with loaded := some h, saved := some h} else {m with current := h}

private def actions : Op → List Action
  | .menu _ os => (List.range os.size).map .choose
  | .dialog _ => [.answer false,.answer true]
  | _ => [.advance]

/-- Sparse trial inputs for intervening tests and compound gates whose
witnesses are not obtained by trying individual endpoint comparisons.
No card identity, destination or successor is supplied by this table. -/
private def hints (c : Cursor) : List Store :=
  let f := fun i v => (Slot.mk .f i, v)
  let g := fun i v => (Slot.mk .g i, v)
  match c.scene, c.pc with
  | 3513, 554 => [[f 308 1, f 309 1, f 310 1, f 312 1, f 313 1], [f 308 1, f 309 1, f 310 1, f 313 1]]
  | 1006, 12 => [[f 100 2], [f 101 2]]
  | 1008, 3 => [[f 100 2], [f 104 2]]
  | 1009, 13 => [[f 100 2], [f 104 2], [f 114 1]]
  | 1516, 423 => [[f 136 1]]
  | 1517, 74 => [[f 126 2, f 146 1, f 819 1], [f 126 3, f 146 1, f 819 1]]
  | 429, 259 => [[f 838 1, f 845 1, f 846 1, f 847 1]]
  | 1005, 41 => [100,101,103].flatMap fun i => [[f i 2, f 320 4], [f i 2]]
  | 4423, 210 => [[f 410 1]]
  | 6429, 117 | 6729, 80 => [[g 0 6, g 2 1]]
  | 6428, 249 => [[f 824 1, f 825 1]]
  | 6428, 263 | 6428, 827 | 6428, 928 | 6428, 1347 => [[f 822 1, f 823 1, f 824 1, f 825 1]]
  | 416, 233 => [[f 2 1, f 6 1]]
  | 416, 481 => [[f 7 1]]
  | 2417, 23 => [[f 203 1, f 301 1], [f 203 1]]
  | 417, 168 => [[f 203 1, f 301 1], [f 203 1, g 1010 7]]
  | 6417, 252 => [[f 3 1, f 808 1]]
  | 419, 7 => [[f 208 1, f 209 1]]
  | 421, 80 => [[f 11 1, f 9 1]]
  | 6422, 37 => [[f 202 1, f 208 1]]
  | 2422, 113 => [[f 213 1]]
  | 423, 226 => [[f 129 1, f 213 1, f 3 1, f 405 1, f 500 1]]
  | 1003, 31 => [[f 100 2]]
  | 1004, 113 => [[f 100 2], [f 101 2]]
  | _, _ => []

abbrev Callers := Std.HashMap Nat (List Cursor)

def callers (p : Program) : Callers := Id.run do
  let mut cs : Callers := {}
  for sc in p.sceneList do
    let some flat := p.sceneTable.findFlat? sc.id | continue
    for h : i in [:flat.code.size] do
      if let .call id _ := flat.code[i].op then
        cs := cs.insert id (⟨sc.id,i+1⟩ :: cs[id]?.getD [])
  return cs

private def stacks (cs : Callers) : Nat → Nat → List (List Cursor)
  | 0, _ => [[]]
  | n+1, id => [] :: (cs[id]?.getD []).flatMap fun c => (stacks cs n c.scene).map (c :: ·)

def search (p : Program) (cs : Thunk Callers) (idx : CardIndex) (x y : CardSite) (jump : Bool)
    (accept : Segment → Bool) : Bool := Id.run do
  let mem := prior (prior {} x) y
  let pos := x.site.cursor
  let rs := stores x.site
  let ds := stores y.site
  let inputs := (rs ++ (rs.flatMap fun r => ds.map (· ++ r)) ++ hints pos).eraseDups
  for stack in stacks cs.get 3 pos.scene do
    for regs in inputs do
      let start : State := {cursor := some pos,regs,stack}
      let mut todo := [(start,mem,([] : List Action))]
      let mut fuel := 5000
      while !todo.isEmpty && fuel > 0 do
        fuel := fuel - 1
        let (s,m,rev)::tail := todo | break
        todo := tail
        let some c := s.cursor | continue
        let some ins := p.fetch c | continue
        for a in actions ins.op do
          if rev.isEmpty && !x.matches s a m then continue
          let some t := execute p s c ins.op a | continue
          if c == y.site.cursor && y.matches s a m then
            let w : Segment := ⟨start,mem,(a::rev).reverse,t⟩
            if (if jump then cross p x y w else direct p idx x.id y.id w) && accept w then return true
          unless jump do
            let ls := layers idx s a m
            if !(if rev.isEmpty then ls.getLast? == some [x.id] else ls.isEmpty) then continue
          todo := (t,recordChoice p m s a,a::rev)::todo
  return false

/-! Universal successor cuts. A frame contains only the stack prefix
pushed since the source. Popping the unknown suffix prevents a proof.
A menu write is retained through its dispatch tests. -/

private structure Frame where
  pc : Cursor
  stack : List Cursor := []
  pick : Option (Slot × Int) := none
  deriving DecidableEq, Hashable, Inhabited

private def Frame.models (f : Frame) (s : State) :=
  s.cursor = some f.pc ∧ (∃ tail, s.stack = f.stack ++ tail) ∧
  ∀ k v, f.pick = some (k,v) → s.regs.read k = v

private def fork (f : Frame) (e : Expr) (yes no : Frame) : List Frame :=
  match e, f.pick with
  | .bin .eq (.read r) (.lit n), some (k,v) =>
    if k == r then [if v == n then yes else no] else [yes,no]
  | _, _ => [yes,no]

private def moves (f : Frame) (op : Op) : List (Action × Option Frame) :=
  let next := {f.pc with pc := f.pc.pc+1}
  let more := {f with pc := next}
  let forget := {more with pick := none}
  match op with
  | .test e j => (fork f e more {f with pc.pc := j}).map (.advance, some ·)
  | .go j => [(.advance,some {f with pc.pc := j})]
  | .jump id j => [(.advance,some {f with pc := ⟨id,j⟩})]
  | .call id j => [(.advance,some {f with pc := ⟨id,j⟩, stack := next::f.stack})]
  | .ret => [(.advance, f.stack.head?.map fun c => {f with pc := c,stack := f.stack.tail})]
  | .returnmenu => [(.advance,none)]
  | .menu r os => (List.range os.size).map fun i => (.choose i,some {more with pick := some (r,i)})
  | .dialog _ => [(.answer false,some forget),(.answer true,some forget)]
  | .set .. | .nameCheck .. => [(.advance,some forget)]
  | _ => [(.advance,some more)]

private theorem fork_mem {f : Frame} {s : State} (h : f.models s) (e : Expr) (y n : Frame) :
    (if e.eval s.regs != 0 then y else n) ∈ fork f e y n := by
  unfold fork
  split
  · split
    · rename_i r v k i he hk eq
      have val := h.2.2 _ _ hk
      simp_all [Expr.eval,truth]
    · split <;> simp
  · split <;> simp

private theorem moves_sound {p : Program} {s t : State} {f : Frame} {a : Action} {o : Op}
    (h : f.models s) (step : execute p s f.pc o a = some t) (live : a ≠ .interrupt) :
    ∃ d, (a,d) ∈ moves f o ∧ ∀ g, d = some g → Frame.models g t := by
  revert live
  apply execute_cases (motive := fun op act u => act ≠ .interrupt →
    ∃ d, (act,d) ∈ moves f op ∧ ∀ g, d = some g → Frame.models g u) step
  all_goals intros
  case test e j _ =>
    have mem := fork_mem h e {f with pc.pc := f.pc.pc+1} {f with pc.pc := j}
    refine ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    split <;> simp [Frame.models,h.2.1,h.2.2] <;> exact h.2.2
  case ret =>
    obtain ⟨tail,eq⟩ := h.2.1
    cases hs : f.stack with
    | nil => simp [moves,hs]
    | cons c cs =>
      rw [hs] at eq
      simp [moves,hs,eq,Frame.models,h.2.2] <;> exact h.2.2
  case menuChoose r os i hi _ =>
    refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
    simp [Frame.models,h.2.1,Store.read_write]
  case call =>
    obtain ⟨tail,eq⟩ := h.2.1
    simp [moves,Frame.models,eq,h.2.2] <;> exact h.2.2
  case dialog r b _ => cases b <;> simp [moves,Frame.models,h.2.1]
  all_goals simp_all [moves,Frame.models,h.2.1,h.2.2] <;> exact h.2.2

/-- Recover the branch outcome from a concrete successor only when the
two instruction addresses differ. -/
private def fact (p : Program) (c : Cursor) (d : Option Frame) : Option (Expr × Bool) := do
  let .test e j := (← p.fetch c).op | none
  guard (j != c.pc+1)
  return (e,(← d).pc == {c with pc := c.pc+1})

private theorem fact_sound {p : Program} {s t : State} {a : Action} {c : Cursor}
    {d : Option Frame} (pos : s.cursor = some c) (step : transition p s a = some t)
    (agrees : ∀ g, d = some g → Frame.models g t) :
    ∀ e b, fact p c d = some (e,b) → (e.eval s.regs != 0) = b := by
  intro e b h
  cases d with
  | none =>
    unfold fact at h
    cases f : p.fetch c with
    | none => simp [f] at h
    | some i => cases op : i.op <;> simp [f,op,Option.bind_eq_some,replay_guard] at h
  | some g =>
    have dest := (agrees g rfl).1
    cases f : p.fetch c with
    | none => simp [fact,f] at h
    | some i =>
      cases op : i.op <;> simp [fact,f,op,Option.bind_eq_some,replay_guard] at h
      obtain ⟨neq,rfl,rfl⟩ := h
      cases a <;> simp [transition,pos,f,op,execute] at step
      split at step <;> rename_i cond <;> subst t <;> simp at dest <;>
        rw [← dest] <;> simp [cond,neq]

private abbrev Fact := Option (Expr × Bool)

private def fixed (q : Fact) : Fact → Option Bool
  | none => some true
  | some (e,b) => q.bind fun (v,t) => if v == e then some (t == b) else none

private def Holds (s : State) (q : Fact) :=
  ∀ e b, q = some (e,b) → (e.eval s.regs != 0) = b

private theorem fixed_sound {s : State} {q : Fact} (bound : Holds s q) (g : Fact)
    (b : Bool) (hb : fixed q g = some b) :
    g.all (fun (e,t) => (e.eval s.regs != 0) == t) = b := by
  match g, q with
  | none, _ => simpa [fixed] using hb
  | some _, none => simp [fixed] at hb
  | some (e,_), some (r,u) =>
    by_cases eq : r = e
    · subst r
      simpa [fixed,bound e u rfl] using hb
    · simp [fixed,eq] at hb

/-- Split a shared scope once for the whole display. Unresolved history
and other predicates are conservatively optional. -/
private def masks (q scope : Fact) (a : Action) : List CardSite → List (List CardSite)
  | [] => [[]]
  | x::xs =>
    let tail := masks q scope a xs
    let branch := fixed q x.site.branch
    let gate := fixed scope x.site.scope
    if !x.site.action.all (· == a) || branch == some false || gate == some false then tail
    else if gate == some true && branch == some true && x.prior.isNone && x.excludedChoices.isEmpty then
      tail.map (x :: ·)
    else tail ++ tail.map (x :: ·)

private theorem masks_mem (xs : List CardSite) (s : State) (m : Choices) (a : Action)
    (live : a ≠ .interrupt) {c : Cursor} (pos : s.cursor = some c)
    (ok : ∀ x ∈ xs, x.site.cursor = c) {q scope : Fact}
    (bound : Holds s q) (gate : Holds s scope) :
    xs.filter (·.matches s a m) ∈ masks q scope a xs := by
  induction xs with
  | nil => simp [masks]
  | cons x xs ih =>
    obtain ⟨cur,rest⟩ := List.forall_mem_cons.mp ok
    have tail := ih rest
    rw [masks]
    split
    · rename_i h
      have miss : x.matches s a m = false := by
        simp only [Bool.or_eq_true,beq_iff_eq] at h
        unfold CardSite.matches Observation.matches
        rcases h with (h|h)|h
        · simp at h
          simp [h]
        · rw [fixed_sound bound _ _ h]; simp
        · rw [fixed_sound gate _ _ h]; simp
      simpa [List.filter_cons,miss] using tail
    · rename_i h
      have act : x.site.action.all (· == a) := by simp at h; exact h.1.1
      split
      · rename_i e
        simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Array.isEmpty_iff,beq_iff_eq] at e
        obtain ⟨⟨⟨u,v⟩,w⟩,z⟩ := e
        have yes : x.matches s a m = true := by
          unfold CardSite.matches Observation.matches
          rw [z,w,fixed_sound bound _ _ v,fixed_sound gate _ _ u]
          simp [pos,cur,act,live]
          rfl
        simp [List.filter_cons,yes,tail]
      · rw [List.filter_cons]
        split <;> simp [tail]

private def scopes (xs : List CardSite) : List Fact :=
  match xs.head?.bind (·.site.scope) with
  | none => [none]
  | some (e,_) => [some (e,true),some (e,false)]

private theorem scope_exists (xs : List CardSite) (s : State) : ∃ q ∈ scopes xs, Holds s q := by
  unfold scopes
  split
  · exact ⟨none,by simp [Holds]⟩
  · rename_i e b h
    refine ⟨some (e,e.eval s.regs != 0),?_,?_⟩
    · cases (e.eval s.regs != 0) <;> simp
    · simp [Holds]

private def small (idx : CardIndex) (c : Cursor) :=
  let xs := (idx[c]?.getD #[]).toList
  xs.length ≤ 8 && xs.all (·.site.cursor == c)

private def groupHits (hits : List CardSite) :=
  let ranks := (hits.map (·.site.order)).eraseDups.mergeSort (· ≤ ·)
  ranks.map fun i => ((hits.filter (·.site.order == i)).map (·.id)).eraseDups

private def views (q : Option (Expr × Bool)) (idx : CardIndex) (c : Cursor) (a : Action) :=
  match idx[c]? with
  | none => [[]]
  | some xs => (scopes xs.toList).flatMap fun g => (masks q g a xs.toList).map groupHits

private theorem view_mem {idx : CardIndex} {c : Cursor} {s : State} (m : Choices) {a : Action}
    (ok : small idx c) (pos : s.cursor = some c) (live : a ≠ .interrupt)
    {q : Option (Expr × Bool)} (bound : ∀ e b, q = some (e,b) → (e.eval s.regs != 0) = b) :
    layers idx s a m ∈ views q idx c a := by
  cases hc : idx[c]? with
  | none => simp [layers,pos,hc,views]; rfl
  | some xs =>
    simp only [small,hc,Option.getD,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    simp only [views,hc,Option.getD]
    obtain ⟨g,mem,gate⟩ := scope_exists xs.toList s
    refine List.mem_flatMap.mpr ⟨g,mem,?_⟩
    exact List.mem_map.mpr ⟨_,masks_mem xs.toList s m a live pos ok.2 bound gate,by simp [layers,pos,hc,groupHits]; rfl⟩

private def after (src : String) : List (List String) → List String
  | x::y::rest => (if x == [src] && y.length == 1 then y else []) ++ after src (y::rest)
  | _ => []

private theorem after_mem {src dst : String} {ls : List (List String)}
    (ok : sameStepEdge src dst ls) : dst ∈ after src ls := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      simp only [sameStepEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      rcases ok with ⟨rfl,rfl⟩ | tail
      · simp [after]
      · exact List.mem_append_right _ (ih tail)

private abbrev Table := Std.HashSet Frame

private def scan (p : Program) (idx : CardIndex) (src : Option String) (f : Frame) :
    Option (List String × List Frame) := do
  guard (small idx f.pc)
  let i ← p.fetch f.pc
  let mut ids := []
  let mut fs := []
  for (a,d) in moves f i.op do
    for ls in views (fact p f.pc d) idx f.pc a do
      ids := (match src with
        | some x => after x ls
        | none => ls.head?.getD []) ++ ids
      if (match src with | some x => ls.getLast? == some [x] | none => ls.isEmpty) then
        fs := (← d)::fs
  return (ids,fs)

private def closed (p : Program) (idx : CardIndex) (ds : List String) (fs : Table)
    (src : Option String) (f : Frame) :=
  small idx f.pc && (p.fetch f.pc).any fun i =>
    (moves f i.op).all fun (a,d) =>
      (views (fact p f.pc d) idx f.pc a).all fun ls =>
        let more := d.any (fs.contains ·)
        match src with
        | some x => (after x ls).all (ds.contains ·) && (ls.getLast? != some [x] || more)
        | none => (ls.head?.getD []).all (ds.contains ·) && (!ls.isEmpty || more)

private def check (p : Program) (idx : CardIndex) (x : String) (c : Cursor) (ds : List String) (fs : Table) :=
  closed p idx ds fs (some x) {pc := c} && fs.toList.all (closed p idx ds fs none)

/-- Compute a candidate frontier independently of the declared successors.
Refuse to certify a partial traversal, including on exhaustion. -/
private def candidate (p : Program) (idx : CardIndex) (x : String) (c : Cursor) :
    Option (List String × Table) := do
  let (ids,starts) ← scan p idx (some x) {pc := c}
  let mut todo := starts
  let mut ds := ids
  let mut fs : Table := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    if fs.contains f then continue
    guard (fs.size ≤ 4000)
    fs := fs.insert f
    let (ys,more) ← scan p idx none f
    ds := ys ++ ds
    todo := more ++ todo
  return (ds,fs)

/-- Require either exclusively simultaneous successors or convergence
to one card. A multi-target approximation after leaving the source may
mix incompatible histories, so it cannot justify a missing-edge error. -/
def frontier (p : Program) (idx : CardIndex) (x : String) (c : Cursor) : Option (List String) := do
  let (ds,fs) ← candidate p idx x c
  guard (fs.isEmpty || ds.eraseDups.length == 1)
  guard (check p idx x c ds fs)
  return ds

private theorem step_closed {p idx ds fs src f} {s t : State} {a : Action}
    (ok : closed p idx ds fs src f) (m : Choices) (model : Frame.models f s)
    (live : a ≠ .interrupt) (step : transition p s a = some t) :
    let ls := layers idx s a m
    let more := ∃ g ∈ fs, Frame.models g t
    match src with
    | some x => (∀ y ∈ after x ls, y ∈ ds) ∧ (ls.getLast? = some [x] → more)
    | none => (∀ y ∈ ls.head?.getD [], y ∈ ds) ∧ (ls = [] → more) := by
  obtain ⟨small',i,fetch,all⟩ := (Bool.and_eq_true_iff.mp ok).imp_right any_ok.mp
  have exec : execute p s f.pc i.op a = some t := by
    simpa [transition,model.1,fetch] using step
  obtain ⟨d,move,agrees⟩ := moves_sound model exec live
  have pass := List.all_eq_true.mp (List.all_eq_true.mp all _ move) _ (view_mem m small' model.1 live (fact_sound model.1 step agrees))
  have go : d.any (fs.contains ·) → ∃ g ∈ fs, Frame.models g t := by
    intro h
    obtain ⟨g,eq,mem⟩ := any_ok.mp h
    exact ⟨g,mem,agrees g eq⟩
  cases src <;> simp [List.all_eq_true] at pass ⊢
  · exact ⟨pass.1,fun h => go (pass.2.resolve_left (by simp [h]))⟩
  · exact ⟨pass.1,fun h => go (pass.2.resolve_left (by simp [h]))⟩

private theorem live_hit {idx : CardIndex} {s : State} {m : Choices} {a : Action}
    (hit : layers idx s a m ≠ []) : a ≠ .interrupt := by
  rintro rfl
  apply hit
  unfold layers
  cases s.cursor with
  | none => rfl
  | some c =>
    cases h : idx[c]? with
    | none => simp [h]; rfl
    | some xs =>
      have empty : xs.toList.filter (·.matches s .interrupt m) = [] := by
        simp [List.filter_eq_nil_iff,CardSite.matches,Observation.matches]
      simp [h,empty,List.eraseDups,List.eraseDups.loop,List.mergeSort]; rfl

private theorem next_closed {p idx ds fs} {s t : State} {m : Choices} {acts : List Action} {y : String}
    (ok : ∀ f ∈ fs, closed p idx ds fs none f)
    (pre : ∃ f ∈ fs, Frame.models f s)
    (run : Epoch.sameRun.permits acts)
    (hit : nextMapped p idx y s m acts = some t) : y ∈ ds := by
  induction acts generalizing s m with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨f,hf,model⟩ := pre
    cases rest with
    | nil =>
      simp only [nextMapped] at hit
      split at hit
      · rename_i head
        have eq := beq_iff_eq.mp head
        have live := live_hit (idx := idx) (s := s) (a := a) (m := m) (by intro e; simp [e] at eq)
        have pass := step_closed (ok f hf) m model live hit
        exact pass.1 y (by simp [eq])
      · contradiction
    | cons b more =>
      simp only [nextMapped,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,List.isEmpty_iff] at hit
      obtain ⟨_,empty,u,step,tail⟩ := hit
      have live : a ≠ .interrupt := by
        rintro rfl
        have titleExit : u = title p s := by
          cases h : p.fetch f.pc with
          | none => simp [transition,model.1,h] at step
          | some i =>
            have e : execute p s f.pc i.op .interrupt = some u := by simpa [transition,model.1,h] using step
            cases op : i.op <;> cases sys : s.syscomEnabled <;> simp [op,execute,sys,guard,failure] at e <;> exact e.symm
        subst u
        cases more <;> cases b <;> simp [nextMapped,layers,title,transition,enterTitle,Epoch.permits] at tail run
      have pass := step_closed (ok f hf) m model live step
      exact ih (pass.2 empty) (by simp [Epoch.permits] at run ⊢; exact run.2) tail

/-- Every same-run direct observation at this physical source is in the
computed frontier, for arbitrary incoming names, stack, store and memory. -/
theorem frontier_sound {p idx x c ds} {s t : State} {m : Choices} {acts : List Action} {y : String}
    (ok : frontier p idx x c = some ds) (pos : s.cursor = some c)
    (run : Epoch.sameRun.permits acts)
    (hit : mappedSegment p idx x y s m acts = some t) : y ∈ ds := by
  simp only [frontier,Option.bind_eq_bind,Option.bind_eq_some,Prod.exists,replay_guard,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,fs,_,_,_,_,cert,rfl⟩ := ok
  simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at cert
  have root : Frame.models {pc := c} s := ⟨pos,⟨s.stack,rfl⟩,by simp⟩
  cases acts with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [mappedSegment] at hit
      split at hit
      · rename_i together
        have mem := after_mem together
        have live := live_hit (idx := idx) (s := s) (a := a) (m := m)
          (by intro h; simp [h,after] at mem)
        exact (step_closed cert.1 m root live hit).1 y mem
      · contradiction
    | cons b more =>
      simp only [mappedSegment,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,beq_iff_eq] at hit
      obtain ⟨_,last,u,step,tail⟩ := hit
      have live := live_hit (idx := idx) (s := s) (a := a) (m := m)
        (by intro h; simp [h] at last)
      have pass := step_closed cert.1 m root live step
      exact next_closed cert.2 (pass.2 last) (by simp [Epoch.permits] at run ⊢; exact run.2) tail

end Clannad.EdgeFlow
