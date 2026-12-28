import Clannad.GlobalInvariants
import Clannad.EndingFlow
import Clannad.EdgeDisplay
import Clannad.FlagBits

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

/-- Include the source action: a chapter boundary can display both cards
on the same step. Partial destination catalogs retain endpoint replay. -/
def cross (p : Program) (idx : Option CardIndex) (src dst : CardSite) (w : Segment) :=
  idx.all (fun cards => nextMapped p cards dst.id w.start w.mem w.acts == some w.stop) &&
  Epoch.sameRun.permits w.acts && w.acts.head?.any (fun a => src.matches w.start a w.mem) &&
    (withHistory p w.start w.mem w.acts.dropLast).any fun (s,m) =>
      w.acts.getLast?.any fun a => dst.matches s a m && transition p s a == some w.stop

private theorem any_ok {α} {f : α → Bool} {o : Option α} : o.any f = true ↔ ∃ a, o = some a ∧ f a := by
  cases o <;> simp

theorem cross_sound {p idx src dst w} (ok : cross p idx src dst w) :
    (∀ cards, idx = some cards → NextMapped p cards dst.id w.start w.mem w.stop) ∧
    Epoch.sameRun.permits w.acts ∧
    (∃ a, w.acts.head? = some a ∧ src.matches w.start a w.mem) ∧
    ∃ s m a, Recorded p w.start w.mem s m ∧ w.acts.getLast? = some a ∧
      dst.matches s a m ∧ transition p s a = some w.stop := by
  simp only [cross, Bool.and_eq_true, any_ok, Prod.exists, beq_iff_eq] at ok
  obtain ⟨⟨⟨front,run⟩,first⟩,s,m,h,a,last,hit,step⟩ := ok
  refine ⟨?_,run,first,s,m,a,withHistory_sound h,last,hit,step⟩
  intro cards eq
  subst idx
  exact nextMapped_sound (beq_iff_eq.mp front)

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

inductive Interval where
  | within (chapter : CardIndex)
  | handoff (destination : Option CardIndex)

def search (p : Program) (cs : Thunk Callers) (interval : Interval) (x y : CardSite)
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
            let ok := match interval with
              | .within idx => direct p idx x.id y.id w
              | .handoff idx => cross p idx x y w
            if ok && accept w then return true
          match interval with
          | .within idx =>
            let ls := layers idx s a m
            if !(if rev.isEmpty then ls.getLast? == some [x.id] else ls.isEmpty) then continue
          | .handoff idx => if idx.any (fun tab => !(layers tab s a m).isEmpty) then continue
          todo := (t,recordChoice p m s a,a::rev)::todo
  return false

/-- Calls push a known continuation. A jump inherits every possible
caller of its source scene, including transitive jumps. -/
private def covers (cs : Callers) (sc pc : Nat) (i : Instr) :=
  match i.op with
  | .call id _ => (cs[id]?.getD []).contains ⟨sc,pc+1⟩
  | .jump id _ => (cs[sc]?.getD []).all (cs[id]?.getD []).contains
  | _ => true

def Returns (p : Program) := {cs : Callers //
  GlobalInvariants.checkProgramAt p (covers cs) (fun _ _ _ => true) = true}

def returns (p : Program) (calls : Callers) : Option (Returns p) := Id.run do
  let mut cs := calls
  let mut jumps := []
  for sc in p.sceneList do
    let some flat := p.sceneTable.findFlat? sc.id | continue
    for i in flat.code do
      if let .jump id _ := i.op then jumps := (sc.id,id)::jumps
  for _ in [:jumps.length+1] do
    let mut changed := false
    for (src,dst) in jumps do
      let old := cs[dst]?.getD []
      let add := (cs[src]?.getD []).filter (!old.contains ·)
      if !add.isEmpty then
        cs := cs.insert dst (add ++ old)
        changed := true
    unless changed do break
  if h : GlobalInvariants.checkProgramAt p (covers cs) (fun _ _ _ => true) then
    return some ⟨cs,h⟩
  return none

private def StackOK (cs : Callers) : Option Cursor → List Cursor → Prop
  | none, _ => True
  | some _, [] => True
  | some c, d::ds => d ∈ cs[c.scene]?.getD [] ∧ StackOK cs (some d) ds

private theorem stack_step {p : Program} (cs : Returns p) {u t : State}
    (move : Step p u t) (h : StackOK cs.val u.cursor u.stack) : StackOK cs.val t.cursor t.stack := by
  obtain ⟨a,run⟩ := move
  cases pos : u.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at run
    obtain ⟨_,_,b⟩ := Option.bind_eq_some.mp run
    obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp b
    cases e; trivial
  | some c =>
    rw [pos] at h
    cases f : p.fetch c <;> simp [transition,pos,f] at run
    rename_i i
    have edge := GlobalInvariants.checkProgramAt_sound cs.property (by intros; rfl) f
    have localPC : ∀ pc, StackOK cs.val (some ⟨c.scene,pc⟩) u.stack := by
      intro pc
      cases st : u.stack <;> rw [st] at h <;> exact h
    revert edge
    apply execute_cases (motive := fun op _ v =>
      covers cs.val c.scene c.pc {i with op} = true → StackOK cs.val v.cursor v.stack) run
    all_goals intros; try exact localPC _
    all_goals try exact True.intro
    case ret =>
      cases st : u.stack with
      | nil => exact True.intro
      | cons => rw [st] at h; exact h.2
    case call => rename_i e; exact ⟨by simpa [covers] using e,localPC _⟩
    case test => split <;> exact localPC _
    case jump =>
      rename_i e
      cases st : u.stack with
      | nil => trivial
      | cons =>
        rw [st] at h
        simp [covers,List.all_eq_true] at e
        exact ⟨e _ h.1,h.2⟩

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

private def moves (cs : Callers) (f : Frame) (op : Op) : List (Action × Option Frame) :=
  let next := {f.pc with pc := f.pc.pc+1}
  let more := {f with pc := next}
  let forget := {more with pick := none}
  match op with
  | .test e j => (fork f e more {f with pc.pc := j}).map (.advance, some ·)
  | .go j => [(.advance,some {f with pc.pc := j})]
  | .jump id j => [(.advance,some {f with pc := ⟨id,j⟩})]
  | .call id j => [(.advance,some {f with pc := ⟨id,j⟩, stack := next::f.stack})]
  | .ret => match f.stack with
    | c::tail => [(.advance,some {f with pc := c,stack := tail})]
    | [] => (.advance,none) :: (cs[f.pc.scene]?.getD []).map fun c => (.advance,some {f with pc := c})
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
    {cs : Callers} (stack : StackOK cs s.cursor s.stack) (h : f.models s) (step : execute p s f.pc o a = some t) (live : a ≠ .interrupt) :
    ∃ d, (a,d) ∈ moves cs f o ∧ (d = none → t.cursor = none) ∧ ∀ g, d = some g → Frame.models g t := by
  revert live
  apply execute_cases (motive := fun op act u => act ≠ .interrupt →
    ∃ d, (act,d) ∈ moves cs f op ∧ (d = none → u.cursor = none) ∧ ∀ g, d = some g → Frame.models g u) step
  all_goals intros
  case test e j _ =>
    have mem := fork_mem h e {f with pc.pc := f.pc.pc+1} {f with pc.pc := j}
    refine ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    split <;> simp [Frame.models,h.2.1,h.2.2] <;> exact h.2.2
  case ret =>
    obtain ⟨tail,eq⟩ := h.2.1
    cases hs : f.stack with
    | nil =>
      rw [h.1] at stack
      cases st : s.stack with
      | nil => exact ⟨none,by simp [moves,hs],by simp [title],by simp⟩
      | cons d ds =>
        rw [st] at stack
        refine ⟨some {f with pc := d},by simp [moves,hs,stack.1],by simp,?_⟩
        simp [Frame.models,hs,h.2.2] <;> exact h.2.2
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
  all_goals simp_all [moves,Frame.models,h.2.1,h.2.2,title] <;> exact h.2.2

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

/-- Distinct equality labels on a shared register cannot both be true. -/
private def separate : Expr → Expr → Bool
  | .bin .eq (.read r) (.lit n), .bin .eq (.read k) (.lit m) => k == r && m != n
  | _,_ => false

private theorem separate_sound {r e : Expr} {s : Store} (diff : separate r e)
    (yes : (r.eval s != 0) = true) : (e.eval s != 0) = false := by
  unfold separate at diff
  split at diff <;> simp_all [Expr.eval,truth]
  omega

/-- Consecutive strict integer thresholds are complementary. -/
private def opposite : Expr → Expr → Bool
  | .bin .lt (.read r) (.lit n), .bin .gt (.read k) (.lit m) => k == r && n == m+1
  | _,_ => false

private theorem opposite_sound {r e : Expr} {s : Store} (h : opposite r e) :
    (e.eval s != 0) = !(r.eval s != 0) := by
  unfold opposite at h
  split at h <;> simp_all [Expr.eval,truth]
  split <;> split <;> simp_all <;> omega

private def fixed (q : Fact) : Fact → Option Bool
  | none => some true
  | some (e,b) => q.bind fun (v,t) => if v == e then some (t == b)
    else if opposite v e then some ((!t) == b) else if t && separate v e then some (!b) else none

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
    · by_cases flip : opposite r e
      · simpa [fixed,eq,flip,opposite_sound (s := s.regs) flip,bound r u rfl] using hb
      by_cases diff : (u && separate r e) = true
      · obtain ⟨rfl,h⟩ := Bool.and_eq_true_iff.mp diff
        have no := separate_sound h (bound r true rfl)
        simpa [fixed,eq,flip,h,no] using hb
      · simp [fixed,eq,flip] at hb; exact (diff (Bool.and_eq_true_iff.mpr hb.1)).elim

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

private def small (idx : CardIndex) (c : Cursor) :=
  let xs := (idx[c]?.getD #[]).toList
  xs.length ≤ 12 && xs.all (·.site.cursor == c)

private def groupHits (hits : List CardSite) :=
  let ranks := (hits.map (·.site.order)).eraseDups.mergeSort (· ≤ ·)
  ranks.map fun i => ((hits.filter (·.site.order == i)).map (·.id)).eraseDups

/-- Carry the displayed scope across the interval until a write may
invalidate it. Split only when there is no surviving scope. -/
private def keep (r : Slot) (q : Fact) := q.filter fun (e,_) => Ending.readsOnly (· != r) e

private def carry (op : Op) (q : Fact) : Fact :=
  match op with
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => keep r q
  | _ => q

private theorem carry_sound {p s c op a t q} (exec : execute p s c op a = some t)
    (gate : Holds s q) (live : a ≠ .interrupt) (inside : t.cursor ≠ none) :
    Holds t (carry op q) := by
  have write : ∀ r v, Holds {s with regs := s.regs.write r v} (keep r q) := by
    intro r v e b h
    simp [keep] at h
    have same := Ending.eval_eq_on_reads (s := s.regs.write r v) (t := s.regs)
      (fun k ne => by simp [Store.read_write,show k ≠ r by simpa using ne]) h.2
    simp [same,gate e b h.1]
  revert live inside
  apply execute_cases (motive := fun o act u =>
    act ≠ .interrupt → u.cursor ≠ none → Holds u (carry o q)) exec
  all_goals intros; try exact gate
  all_goals try exact write _ _
  all_goals try contradiction
  case test => split <;> exact gate
  case ret => rename_i h; split at * <;> first | exact gate | exact (h rfl).elim

open Verify.RouteExclusion (Agree put put_sound)
open Verify.EventNecessity (eval eval_sound)

/-- Track exact writes and the volatile projection of the source display
until the next observation. An unknown write kills just its destination. -/
private def update (vs : Store) (op : Op) (a : Action) :=
  match op,a with
  | .set k e,_ => put vs k (if (vs.lookup k).isSome || vs.length < 12 then eval vs.lookup e else none)
  | .menu k _,.choose i => put vs k (some i)
  | .dialog k,_ | .nameCheck k ..,_ => put vs k none
  | _,_ => vs

private theorem update_sound {p s c op a t vs} (exec : execute p s c op a = some t)
    (agr : Agree vs s.regs) (live : a ≠ .interrupt) (inside : t.cursor ≠ none) :
    Agree (update vs op a) t.regs := by
  revert live inside
  apply execute_cases (motive := fun o act u =>
    act ≠ .interrupt → u.cursor ≠ none → Agree (update vs o act) u.regs) exec
  all_goals intros; try exact agr
  all_goals try contradiction
  case test => split <;> exact agr
  case ret => rename_i h; split at * <;> first | exact agr | exact (h rfl).elim
  case set =>
    simp only [update]
    apply put_sound agr
    split
    · exact fun _ => eval_sound agr
    · simp
  all_goals simp only [update]; apply put_sound agr; simp

private abbrev Point := Frame × Fact × Store

private def Point.matchesState (z : Point) (s : State) := z.1.models s ∧ Holds s z.2.1 ∧ Agree z.2.2 s.regs

private def alternatives (q next : Fact) : List Fact :=
  match q with
  | some _ => [q]
  | none =>
    match next with
    | some (e,_) => [some (e,true),some (e,false)]
    | none => [none]

private theorem alternatives_mem {s q} (h : Holds s q) (next : Fact) :
    ∃ b ∈ alternatives q next, Holds s b := by
  unfold alternatives
  split
  · exact ⟨_,by simp,h⟩
  · split
    · rename_i e _
      refine ⟨some (e,e.eval s.regs != 0),?_,by simp [Holds]⟩
      cases (e.eval s.regs != 0) <;> simp
    · exact ⟨none,by simp,by simp [Holds]⟩

private def scopeAt (src : Option String) (xs : List CardSite) : Fact :=
  let label := xs.find? fun x => src == some x.id &&
    (x.site.scope matches some (.bin .eq (.read _) (.lit _),_))
  (label.orElse fun _ => xs.head?).bind (·.site.scope)

/-- A card can ask about a later test than the one at its cursor.
Split the displayed predicate when the current VM test cannot decide it. -/
private def splitBranch (q br : Fact) := if (fixed q br).isSome then q else none

private def views (src : Option String) (q known : Fact) (idx : CardIndex) (c : Cursor) (a : Action) :=
  if fixed known q == some false then [] else
  match idx[c]? with
  | none => [(known,[])]
  | some xs =>
    let gs := alternatives known (scopeAt src xs.toList)
    let br := xs.toList.findSome? (·.site.branch)
    gs.flatMap fun g =>
      (alternatives (splitBranch q br) br).flatMap fun b =>
        (masks b g a xs.toList).map fun hits => (g.orElse fun _ => b,groupHits hits)

private theorem view_mem {src : Option String} {idx : CardIndex} {c : Cursor} {s : State} (m : Choices) {a : Action}
    (ok : small idx c) (pos : s.cursor = some c) (live : a ≠ .interrupt)
    {q known : Fact} (bound : Holds s q) (scope : Holds s known) :
    ∃ g, (g,layers idx s a m) ∈ views src q known idx c a ∧ Holds s g := by
  have compat : fixed known q ≠ some false := by
    intro h
    have no := fixed_sound scope _ _ h
    cases q with
    | none => contradiction
    | some pair => simp [bound _ _ rfl] at no
  cases hc : idx[c]? with
  | none => exact ⟨known,by simp [layers,pos,hc,views,compat]; rfl,scope⟩
  | some xs =>
    simp only [small,hc,Option.getD,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    simp only [views,hc,Option.getD,beq_iff_eq,compat,↓reduceIte]
    obtain ⟨g,mem,gate⟩ := alternatives_mem scope (scopeAt src xs.toList)
    let br := xs.toList.findSome? (·.site.branch)
    have hbnd : Holds s (splitBranch q br) := by
      unfold splitBranch
      split <;> first | exact bound | simp [Holds]
    obtain ⟨b,hb,valid⟩ := alternatives_mem hbnd br
    refine ⟨g.orElse (fun _ => b),List.mem_flatMap.mpr ⟨g,mem,?_⟩,by cases g <;> first | exact valid | exact gate⟩
    refine List.mem_flatMap.mpr ⟨b,hb,?_⟩
    exact List.mem_map.mpr ⟨_,masks_mem xs.toList s m a live pos ok.2 valid gate,by simp [layers,pos,hc,groupHits]; rfl⟩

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

private abbrev Table := Std.HashSet Point

/-- A projection can eliminate an impossible test polarity, but unknown
operands never rule a row out. -/
private def compatible (vs : Store) (q : Fact) :=
  q.all fun (e,b) => (Verify.EventNecessity.eval vs.lookup e).all fun v => (v != 0) == b

private theorem compatible_ok {s : State} {vs q} (agr : Verify.RouteExclusion.Agree vs s.regs)
    (h : Holds s q) : compatible vs q := by
  cases q with
  | none => rfl
  | some g =>
    cases e : Verify.EventNecessity.eval vs.lookup g.1 with
    | none => simp [compatible,e]
    | some v => simp [compatible,e,← Verify.EventNecessity.eval_sound agr e,h _ _ rfl]

open EdgeDisplay (Prefix Index)

/-- After observing the shared ending test, only the latch and the two
ending selectors are needed. Drop the April prefix and old menu index. -/
private def needed (c : Cursor) (k : Slot) :=
  if c == ⟨1517,74⟩ then [136,145,146].contains k.index else k.index != 1089

-- Keep route selectors across long intervals even after widening.
private def selector (k : Slot) := [9,11,213,410,610,636,838,839,125,19,20,307,313,314,321,512,513,837,128,215].contains k.index

private def wideStore (vs : Store) := vs.filter (selector ·.1)

private theorem wide_ok {vs s} (h : Agree vs s) : Agree (wideStore vs) s := by
  intro k v hv
  unfold wideStore at hv
  rw [Store.lookupFilter vs selector] at hv
  split at hv <;> first | contradiction | exact h _ _ hv

private def retain (c : Cursor) (r : Store) := r.filter (fun k => needed c k.1)

private theorem retain_ok {vs s c} (h : Agree vs s) : Agree (retain c vs) s := by
  intro k v hv
  unfold retain at hv
  rw [Store.lookupFilter vs (needed c)] at hv
  split at hv <;> first | contradiction | exact h _ _ hv

/-- Restored projections apply only at the source. Transit steps keep
the ordinary local overapproximation, even across a history transfer. -/
private def lookup {p idx} (tab : Index p idx) (src : Option String) (c : Cursor) :=
  if src.isSome || !EdgeDisplay.requiresSave idx c then tab.get? c else none

private def display {p idx} (tab : Index p idx) (src : Option String) (q known : Fact)
    (vs : Store) (c : Cursor) (a : Action) (top : List Cursor) : List ((Fact × Store) × List (List String)) :=
  if !compatible vs q then [] else
  match lookup tab src c with
  | none => ((views src q known idx c a).filter fun r => compatible vs r.1).map fun (g,ls) => ((g,vs),ls)
  | some rows =>
    let split := alternatives known (scopeAt src (idx[c]?.getD #[]).toList)
    (rows.val a (if src.isSome then some top else none) (q.map Prod.snd)).flatMap fun (r,ls) =>
      if compatible r q && vs.all (fun (k,_) => (r.lookup k).all (fun v => (vs.lookup k).all (· == v))) then
        (split.filter (fun g => compatible r g && compatible vs g)).map fun g =>
          ((g,if src.isSome then retain c r else vs),ls)
      else []

private def allowed {p idx} (tab : Index p idx) (src : Option String) (c : Cursor) :=
  (lookup tab src c).isSome || small idx c

/-- Without an entry index the original local cut accepts arbitrary memory. -/
def Admitted {p idx} (tab : Index p idx) (s : State) (m : Choices) :=
  (∀ c, tab.get? c = none) ∨ Prefix p s m

private theorem display_mem {p idx} {tab : Index p idx} {src c s a m q known vs top}
    (caller : src.isSome → (tab.get? c).isSome → top = s.stack.take 2)
    (pre : Admitted tab s m) (saved : src.isSome → (tab.get? c).isSome → EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m)
    (ok : allowed tab src c) (pos : s.cursor = some c)
    (pol : EdgeDisplay.Polarity p c s (q.map Prod.snd))
    (live : a ≠ .interrupt) (bound : Holds s q) (scope : Holds s known) (reg : Agree vs s.regs) :
    ∃ g r, ((g,r),layers idx s a m) ∈ display tab src q known vs c a top ∧ Holds s g ∧ Agree r s.regs := by
  simp only [display,compatible_ok reg bound,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  cases h : lookup tab src c with
  | none =>
    obtain ⟨g,hg,gate⟩ := view_mem (src := src) m (by simpa [allowed,h] using ok) pos live bound scope
    exact ⟨g,vs,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hg,compatible_ok reg gate⟩,rfl⟩,gate,reg⟩
  | some rows =>
    unfold lookup at h
    split at h <;> try contradiction
    have restore : EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m := by
      intro need
      apply saved _ (by simp [h]) need
      simp_all
    have entry := pre.resolve_left (fun no => by simp [no] at h)
    obtain ⟨r,mem,agr⟩ := rows.property entry restore pos a (if src.isSome then some top else none) _ pol (by
      split <;> simp_all [Option.all])
    obtain ⟨g,hg,gate⟩ := alternatives_mem scope (scopeAt src (idx[c]?.getD #[]).toList)
    have agree : vs.all (fun (k,_) => (r.lookup k).all (fun v => (vs.lookup k).all (· == v))) := by
      apply List.all_eq_true.mpr
      rintro ⟨k,w⟩ _
      cases e : r.lookup k <;> cases f : vs.lookup k <;> simp [e,f]
      exact (reg k _ f).symm.trans (agr k _ e)
    refine ⟨g,if src.isSome then retain c r else vs,List.mem_flatMap.mpr ⟨_,mem,?_⟩,gate,
      by split <;> first | exact retain_ok agr | exact reg⟩
    simp only [compatible_ok agr bound,agree,Bool.and_self,if_true]
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,by simp [compatible_ok agr gate,compatible_ok reg gate]⟩,rfl⟩

private def scan (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx) (src : Option String) (z : Point) :
    Option (List String × List Point) := do
  let f := z.1
  guard (allowed tab src f.pc)
  let some i := p.fetch f.pc | return ([],[])
  let mut ids := []
  let mut fs := []
  for (a,d) in moves cs.val f i.op do
    for ((g,r),ls) in display tab src (fact p f.pc d) z.2.1 z.2.2 f.pc a f.stack do
      ids := (match src with
        | some x => after x ls
        | none => ls.head?.getD []) ++ ids
      if (match src with | some x => ls.getLast? == some [x] | none => ls.isEmpty) then
        if let some next := d then fs := (next,carry i.op g,update r i.op a)::fs
  return (ids,fs)

private def closed (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx) (ds : List String) (fs : Table)
    (src : Option String) (z : Point) :=
  let f := z.1
  allowed tab src f.pc && (p.fetch f.pc).all fun i =>
    (moves cs.val f i.op).all fun (a,d) =>
      (display tab src (fact p f.pc d) z.2.1 z.2.2 f.pc a f.stack).all fun ((g,r),ls) =>
        let more := d.all (fun next => fs.contains (next,carry i.op g,update r i.op a) ||
          fs.contains (next,carry i.op g,wideStore (update r i.op a)))
        match src with
        | some x => (after x ls).all (ds.contains ·) && (ls.getLast? != some [x] || more)
        | none => (ls.head?.getD []).all (ds.contains ·) && (!ls.isEmpty || more)

/-- A title state cannot produce another observation without a new entry. -/
private theorem active {p idx y s m acts t} (run : Epoch.sameRun.permits acts)
    (hit : nextMapped p idx y s m acts = some t) : s.cursor ≠ none := by
  intro h
  cases acts with
  | nil => contradiction
  | cons a rest => cases rest <;> cases a <;>
      simp [nextMapped,layers,h,transition,enterTitle,Epoch.permits] at hit run

open Verify.EventNecessity (hot predecessors checkLive Dead dead_step)

/-- A return matters only if its continuation, or a deeper caller, can
lead back to this chapter. Unknown deeper stacks remain live. -/
private def useful (g : Solver.Graph) (live : Array Bool) (cs : Callers) : Nat → Cursor → Bool
  | 0, _ => true
  | n+1, c => hot live (g.vertex c) || (cs[c.scene]?.getD []).any (useful g live cs n)

private theorem cold {g live cs c} {s : State} (stack : StackOK cs s.cursor s.stack)
    (pos : s.cursor = some c) (n : Nat) (off : useful g live cs n c = false) :
    Dead g live s := by
  have all : ∀ (k : Nat) (pc : Cursor) (xs : List Cursor), StackOK cs (some pc) xs →
      useful g live cs k pc = false → ∀ d ∈ xs, hot live (g.vertex d) = false := by
    intro k
    induction k with
    | zero => intros; contradiction
    | succ k ih =>
      intro pc xs valid h
      cases xs with
      | nil => simp
      | cons r rs =>
        simp [useful] at h
        have hr := h.2 r valid.1
        rw [List.forall_mem_cons]
        refine ⟨?_,ih r rs valid.2 hr⟩
        cases k with
        | zero => contradiction
        | succ => simp [useful] at hr; exact hr.1
  refine ⟨?_,all n c s.stack (pos ▸ stack) off⟩
  cases n with
  | zero => contradiction
  | succ => simp [useful] at off; simpa [pos] using off.1

def Cone (p : Program) (cs : Returns p) (idx : CardIndex) := {needed : Cursor → Bool //
  ∀ {s t m acts y c}, StackOK cs.val s.cursor s.stack → s.cursor = some c →
    Epoch.sameRun.permits acts → nextMapped p idx y s m acts = some t → needed c = true}

def goals (g : Solver.Graph) (idx : CardIndex) := idx.keys.toArray.map g.vertex

theorem checkCone_sound {p idx g live} (ok : checkLive p g (goals g idx) live)
    {s t : State} {m acts y} (run : Epoch.sameRun.permits acts)
    (hit : nextMapped p idx y s m acts = some t) : ¬Dead g live s := by
  intro off
  induction acts generalizing s m with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨c,pos⟩ := Option.ne_none_iff_exists'.mp (active run hit)
    cases rest with
    | nil =>
      have mem : c ∈ idx.keys := by
        rw [Std.HashMap.mem_keys]
        apply Classical.byContradiction; intro miss
        have no : idx[c]? = none := Std.HashMap.getElem?_eq_none miss
        simp [nextMapped,layers,pos,no,Id.run] at hit
      have h := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp ok).1
        (g.vertex c) (Array.mem_map.mpr ⟨c,by simpa using mem,rfl⟩)
      simp [off.1 c pos] at h
    | cons b more =>
      simp only [nextMapped,Option.bind_eq_bind,Option.bind_eq_some,replay_guard] at hit
      obtain ⟨_,_,u,step,tail⟩ := hit
      have sub : Epoch.sameRun.permits (b::more) := by simp [Epoch.permits] at run ⊢; exact run.2
      exact ih sub tail (dead_step ok off (by simp [pos]) step)

def cone (p : Program) (cs : Returns p) (idx : CardIndex) (g : Solver.Graph) : Cone p cs idx :=
  let live := predecessors g (goals g idx)
  if h : checkLive p g (goals g idx) live then
    ⟨useful g live cs.val 4,fun stack pos run hit => by
      apply Classical.byContradiction; intro no; simp at no
      exact checkCone_sound h run hit (cold stack pos 4 no)⟩
  else ⟨fun _ => true,by intros; rfl⟩

theorem stackPrefix_sound {cs c xs} (h : StackOK cs (some c) xs) (n : Nat) :
    xs.take n ∈ stacks cs n c.scene := by
  induction n generalizing xs c with
  | zero => simp [stacks]
  | succ n ih =>
    cases xs with
    | nil => simp [stacks]
    | cons d ds =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,h.1,List.mem_map.mpr ⟨_,ih h.2,rfl⟩⟩)

/-- A shared submenu can return through another shared helper. Enumerate
two frames at projected sources, leaving the deeper suffix arbitrary. -/
private def rootsAt {p idx} (cs : Returns p) (tab : Index p idx) (c : Cursor) (seed : Store) : List Point :=
  let callers := if (tab.get? c).isSome then stacks cs.val 2 c.scene else [[]]
  callers.map fun stack => ({pc := c,stack},none,seed)

private def check (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx) (cone : Cone p cs idx) (x : String) (c : Cursor) (seed : Store) (ds : List String) (fs : Table) :=
  (rootsAt cs tab c seed).all (closed p cs idx tab ds fs (some x)) &&
    fs.toList.all fun z => !cone.val z.1.pc || closed p cs idx tab ds fs none z

/-- Compute a candidate frontier independently of the declared successors.
Refuse to certify a partial traversal, including on exhaustion. -/
private def candidate (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx) (cone : Cone p cs idx) (x : String) (c : Cursor) (seed : Store) :
    Option (List String × Table) := do
  let batches ← (rootsAt cs tab c seed).mapM (scan p cs idx tab (some x))
  let ids := batches.flatMap Prod.fst
  let starts := batches.flatMap Prod.snd
  let limit := if !(EdgeDisplay.extra c).isEmpty then 3800 else 500
  let mut todo := starts
  let mut ds := ids
  let mut fs : Table := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    -- Widen long intervals by dropping non-selector facts. Closure independently
    -- checks every transition into the coarser table.
    let f := if fs.size > limit then (f.1,f.2.1,wideStore f.2.2) else f
    if fs.contains f then continue
    guard (fs.size ≤ 25000)
    fs := fs.insert f
    if !cone.val f.1.pc then continue
    let (ys,more) ← scan p cs idx tab none f
    ds := ys ++ ds
    todo := more ++ todo
  return (ds.eraseDups,fs)

/-- This is an upper bound, not evidence that each destination is reachable. -/
def seeded (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx) (cone : Cone p cs idx) (x : String) (c : Cursor) (seed : Store) : Option (List String × Bool) := do
  let (ds,fs) ← candidate p cs idx tab cone x c seed
  guard (check p cs idx tab cone x c seed ds fs)
  return (ds,fs.isEmpty)

def frontier (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx)
    (cone : Cone p cs idx) (x : String) (c : Cursor) := seeded p cs idx tab cone x c []

private theorem step_closed {p cs idx tab ds fs src z} {s t : State} {a : Action}
    (caller : src.isSome → (tab.get? z.1.pc).isSome → z.1.stack = s.stack.take 2)
    (ok : closed p cs idx tab ds fs src z) (m : Choices) (pre : Admitted tab s m)
    (saved : src.isSome → (tab.get? z.1.pc).isSome → EdgeDisplay.requiresSave idx z.1.pc → EdgeDisplay.Restored p s m)
    (model : Point.matchesState z s)
    (stack : StackOK cs.val s.cursor s.stack)
    (live : a ≠ .interrupt) (step : transition p s a = some t) :
    let ls := layers idx s a m
    let more := t.cursor ≠ none → ∃ g ∈ fs, Point.matchesState g t
    match src with
    | some x => (∀ y ∈ after x ls, y ∈ ds) ∧ (ls.getLast? = some [x] → more)
    | none => (∀ y ∈ ls.head?.getD [], y ∈ ds) ∧ (ls = [] → more) := by
  obtain ⟨small',all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,fetch⟩ : ∃ i, p.fetch z.1.pc = some i := by
    cases h : p.fetch z.1.pc <;> simp [transition,model.1.1,h] at step ⊢
  rw [fetch] at all
  have exec : execute p s z.1.pc i.op a = some t := by
    simpa [transition,model.1.1,fetch] using step
  obtain ⟨d,move,stop,agrees⟩ := moves_sound stack model.1 exec live
  have pol : EdgeDisplay.Polarity p z.1.pc s ((fact p z.1.pc d).map Prod.snd) := by
    intro e b test h
    apply fact_sound model.1.1 step agrees e b
    cases op : i.op <;> simp [EdgeDisplay.testAt,fetch,op] at test
    subst e
    cases d <;> simp [fact,fetch,op,Option.bind_eq_some,replay_guard] at h ⊢
    exact h
  obtain ⟨g,r,view,gate,reg⟩ := display_mem (src := src) caller pre saved small' model.1.1
    pol live (fact_sound model.1.1 step agrees) model.2.1 model.2.2
  have pass := List.all_eq_true.mp (List.all_eq_true.mp all _ move) _ view
  have go : d.all (fun next => fs.contains (next,carry i.op g,update r i.op a) ||
          fs.contains (next,carry i.op g,wideStore (update r i.op a))) →
      t.cursor ≠ none → ∃ k ∈ fs, Point.matchesState k t := by
    intro h inside
    cases d with
    | none => exact (inside (stop rfl)).elim
    | some f =>
      rcases Bool.or_eq_true_iff.mp h with exactRow|wide
      · exact ⟨_,exactRow,agrees f rfl,carry_sound exec gate live inside,update_sound exec reg live inside⟩
      · exact ⟨_,wide,agrees f rfl,carry_sound exec gate live inside,wide_ok (update_sound exec reg live inside)⟩
  cases src <;> simp [List.all_eq_true,-Prod.exists] at pass ⊢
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

private theorem next_closed {p cs idx tab ds fs} {cone : Cone p cs idx} {s t : State} {m : Choices} {acts : List Action} {y : String}
    (ok : ∀ f ∈ fs, (!cone.val f.1.pc || closed p cs idx tab ds fs none f) = true)
    (valid : Admitted tab s m) (pre : ∃ f ∈ fs, Point.matchesState f s)
    (stack : StackOK cs.val s.cursor s.stack)
    (run : Epoch.sameRun.permits acts)
    (hit : nextMapped p idx y s m acts = some t) : y ∈ ds := by
  induction acts generalizing s m with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨f,hf,model⟩ := pre
    have need := cone.property stack model.1.1 run hit
    have checked := (Bool.or_eq_true_iff.mp (ok f hf)).resolve_left (by simp [need])
    cases rest with
    | nil =>
      simp only [nextMapped] at hit
      split at hit
      · rename_i head
        have eq := beq_iff_eq.mp head
        have live := live_hit (idx := idx) (s := s) (a := a) (m := m) (by intro e; simp [e] at eq)
        have pass := step_closed (by simp) checked m valid (by simp) model stack live hit
        exact pass.1 y (by simp [eq])
      · contradiction
    | cons b more =>
      simp only [nextMapped,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,List.isEmpty_iff] at hit
      obtain ⟨_,empty,u,step,tail⟩ := hit
      have live : a ≠ .interrupt := by
        rintro rfl
        have titleExit : u = title p s := by
          cases h : p.fetch f.1.pc with
          | none => simp [transition,model.1.1,h] at step
          | some i =>
            have e : execute p s f.1.pc i.op .interrupt = some u := by simpa [transition,model.1.1,h] using step
            cases op : i.op <;> cases sys : s.syscomEnabled <;> simp [op,execute,sys,guard,failure] at e <;> exact e.symm
        subst u
        cases more <;> cases b <;> simp [nextMapped,layers,title,transition,enterTitle,Epoch.permits] at tail run
      have pass := step_closed (by simp) checked m valid (by simp) model stack live step
      have sub : Epoch.sameRun.permits (b::more) := by simp [Epoch.permits] at run ⊢; exact run.2
      have morePre : Admitted tab u (recordChoice p m s a) :=
        valid.imp_right fun r => r.step (by simp [model.1.1]) step
          (Option.isSome_iff_ne_none.mpr (active sub tail))
      exact ih morePre (pass.2 empty (active sub tail)) (stack_step cs ⟨a,step⟩ stack) sub tail

/-- Every same-run direct observation at this physical source is in the
computed frontier. A restored school session is required only for a
source actually projected using the archive. -/
theorem seeded_sound {seed p cs idx tab cone x c ds immediate} {s t : State} {m : Choices} {acts : List Action} {y : String}
    (agr : Agree seed s.regs) (ok : seeded p cs idx tab cone x c seed = some (ds,immediate)) (pos : s.cursor = some c)
    {initial : State} (empty : initial.stack = []) (reach : Reachable p initial s)
    (valid : Admitted tab s m)
    (saved : (tab.get? c).isSome → EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m)
    (run : Epoch.sameRun.permits acts)
    (hit : mappedSegment p idx x y s m acts = some t) : y ∈ ds := by
  simp only [seeded,Option.bind_eq_bind,Option.bind_eq_some,Prod.exists,replay_guard,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ys,fs,_,_,cert,eq⟩ := ok
  cases eq
  simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at cert
  have stack := reach.invariant (P := fun u => StackOK cs.val u.cursor u.stack)
    (fun _ _ => stack_step cs) (by change StackOK cs.val initial.cursor initial.stack; rw [empty]; cases initial.cursor <;> trivial)
  have start : ∃ z ∈ rootsAt cs tab c seed, Point.matchesState z s ∧
      ((tab.get? z.1.pc).isSome → z.1.stack = s.stack.take 2) := by
    by_cases h : (tab.get? c).isSome
    · change StackOK cs.val s.cursor s.stack at stack
      rw [pos] at stack
      refine ⟨({pc := c,stack := s.stack.take 2},none,seed),?_,?_⟩
      · simp only [rootsAt,h,if_true]
        exact List.mem_map.mpr ⟨_,stackPrefix_sound stack 2,rfl⟩
      · exact ⟨⟨⟨pos,⟨s.stack.drop 2,(List.take_append_drop 2 s.stack).symm⟩,by simp⟩,
          by simp [Holds],agr⟩,fun _ => rfl⟩
    exact ⟨({pc := c},none,seed),by simp [rootsAt,h],by simp [Point.matchesState,Frame.models,pos,h,Holds,agr]⟩
  obtain ⟨z,hz,root,top⟩ := start
  have savedRoot : (tab.get? z.1.pc).isSome → EdgeDisplay.requiresSave idx z.1.pc → EdgeDisplay.Restored p s m := by
    rwa [Option.some.inj (root.1.1.symm.trans pos)]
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
        exact (step_closed (fun _ => top) (cert.1 z hz) m valid (fun _ => savedRoot) root stack live hit).1 y mem
      · contradiction
    | cons b more =>
      simp only [mappedSegment,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,beq_iff_eq] at hit
      obtain ⟨_,last,u,step,tail⟩ := hit
      have live := live_hit (idx := idx) (s := s) (a := a) (m := m)
        (by intro h; simp [h] at last)
      have pass := step_closed (fun _ => top) (cert.1 z hz) m valid (fun _ => savedRoot) root stack live step
      have sub : Epoch.sameRun.permits (b::more) := by simp [Epoch.permits] at run ⊢; exact run.2
      have morePre : Admitted tab u (recordChoice p m s a) :=
        valid.imp_right fun r => r.step (by simp [pos]) step
          (Option.isSome_iff_ne_none.mpr (active sub tail))
      exact next_closed (cone := cone) cert.2 morePre (pass.2 last (active sub tail)) (stack_step cs ⟨a,step⟩ stack) sub tail

/-- Every same-run direct observation at this physical source is in the
computed frontier. A restored school session is required only for a
source actually projected using the archive. -/
theorem frontier_sound {p cs idx tab cone x c ds immediate} {s t : State} {m : Choices} {acts : List Action} {y : String}
    (ok : frontier p cs idx tab cone x c = some (ds,immediate)) (pos : s.cursor = some c)
    {initial : State} (empty : initial.stack = []) (reach : Reachable p initial s)
    (valid : Admitted tab s m)
    (saved : (tab.get? c).isSome → EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m)
    (run : Epoch.sameRun.permits acts)
    (hit : mappedSegment p idx x y s m acts = some t) : y ∈ ds := by
  exact seeded_sound (seed := []) (by simp [Agree]) ok pos empty reach valid saved run hit

/-- Every physical binding must close, including bindings which contribute
no successors because execution ends before the next chapter observation. -/
def covered (cuts : List (List String × Bool)) (declared : String → Bool) :=
  cuts.all fun cut => cut.1.all declared

theorem covered_sound {p cs idx tab cone x roots cuts declared} {s t : State} {m : Choices}
    {acts : List Action} {y : String} {c : Cursor}
    (ok : List.mapM (frontier p cs idx tab cone x) roots = some cuts)
    (all : covered cuts declared) (mem : c ∈ roots) (pos : s.cursor = some c)
    {initial : State} (empty : initial.stack = []) (reach : Reachable p initial s)
    (valid : Admitted tab s m)
    (saved : (tab.get? c).isSome → EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m)
    (run : Epoch.sameRun.permits acts)
    (hit : mappedSegment p idx x y s m acts = some t) : declared y := by
  induction roots generalizing cuts with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨⟨ds,immediate⟩,cut,rest,more,rfl⟩ := ok
    obtain ⟨here,others⟩ := Bool.and_eq_true_iff.mp all
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.all_eq_true.mp here _ (frontier_sound cut pos empty reach valid saved run hit)
    · exact ih more others later

namespace Progress

-- A protected interval starts just after its guard or write. A call made
-- after the orb grant may return inside the interval, so protect its return
-- address as well. The wish intervals instead contain no calls at all.
private def wish (c : Cursor) :=
  (c.scene == 6429 && 117 < c.pc && c.pc ≤ 144) ||
  (c.scene == 6729 && 80 < c.pc && c.pc ≤ 107)

private def gain (c : Cursor) := c.scene == 5430 && 2495 < c.pc && c.pc ≤ 2670

private def guardExpr : Expr :=
  .bin .and (.bin .eq (.read ⟨.g,2⟩) (.lit 1)) (.bin .eq (.read ⟨.g,32⟩) (.lit 0))

private def zero (i : Nat) : Expr := .bin .eq (.read ⟨.g,i⟩) (.lit 0)

private def clean (c : Cursor) (k : Slot) :=
  k != ⟨.g,30⟩ && (k != ⟨.g,6⟩ || gain c) &&
    (!wish c || (k != ⟨.g,2⟩ && k != ⟨.g,32⟩))

private def safe (c : Cursor) (op : Op) :=
  let d := {c with pc := c.pc+1}
  let normal := (!wish d || wish c) && (!gain d || gain c)
  let dest := fun (t : Cursor) => !wish t && (!gain t || gain c)
  match op with
  | .test e j =>
    (!wish d || wish c || e == guardExpr) && (!gain d || gain c) &&
    !wish {c with pc := j} && (!gain {c with pc := j} || gain c || e == zero 6 || e == zero 30)
  | .go j => dest {c with pc := j}
  | .jump sc j => dest ⟨sc,j⟩
  | .call sc j => dest ⟨sc,j⟩ && !wish d && (!gain d || gain c)
  | .set k e => (k == (⟨.g,30⟩ : Slot) && e == Expr.lit 1 && !wish d) || (normal && clean c k)
  | .menu k _ | .dialog k | .nameCheck k .. => normal && clean c k
  | _ => normal

private def atPC (sc pc : Nat) (i : Instr) := safe ⟨sc,pc⟩ i.op
private def packed (sc base len : Nat) :=
  (List.range len).all fun j => safe ⟨sc,base+j⟩ (.nar none)

def audit (p : Program) :=
  p.mode != ⟨.g,6⟩ && p.mode != ⟨.g,30⟩ &&
  GlobalInvariants.checkProgramAt p atPC packed

private def Light (r : Store) := r.read ⟨.g,30⟩ ≠ 0
private def Clear (r : Store) := r.read ⟨.g,6⟩ ≠ 0 → Light r
private def Site (c : Cursor) (r : Store) :=
  (wish c → guardExpr.eval r ≠ 0) ∧ (gain c → Light r)
private def Stack (xs : List Cursor) (r : Store) :=
  ∀ d ∈ xs, (!wish d) = true ∧ (gain d → Light r)
private def Inv (s : State) :=
  Clear s.regs ∧ Stack s.stack s.regs ∧ ∀ c, s.cursor = some c → Site c s.regs

private theorem preserve {p : Program} {s t : State} (ok : audit p) (step : Step p s t)
    (h : Inv s) : Inv t := by
  obtain ⟨⟨m6,m30⟩,code⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨a,act⟩ := step
  obtain ⟨clear,stk,atSite⟩ := h
  have reset : Inv (title p s) := by
    have a6 := Ne.symm (bne_iff_ne.mp m6)
    have a30 := Ne.symm (bne_iff_ne.mp m30)
    simp [Inv,Stack,title,Clear,Light,GlobalInvariants.titleUpdate_read_ne a6,
      GlobalInvariants.titleUpdate_read_ne a30,Store.read_persistent]
    exact clear
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at act
    obtain ⟨_,_,b⟩ := Option.bind_eq_some.mp act
    obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp b
    cases e
    simp [Inv,Clear,Light,Store.read_persistent,Stack,Site,wish,gain]
    exact clear
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at act
    rename_i ins
    have pass : safe c ins.op := GlobalInvariants.checkProgramAt_sound code (by
      intro sc b n q valid lo hi line serial
      have r := List.all_eq_true.mp valid (q-b) (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le lo] at r
      exact r) f
    have here := atSite c pos
    let d := {c with pc := c.pc+1}
    have next (v : Cursor) (w : !wish v || wish c) (g : !gain v || gain c) :
        Inv {s with cursor := some v} := by
      simp only [Bool.or_eq_true,Bool.not_eq_true'] at w g
      exact ⟨clear,stk,by rintro _ ⟨⟩; exact ⟨fun a => here.1 (w.resolve_left (by simp [a])),
        fun a => here.2 (g.resolve_left (by simp [a]))⟩⟩
    have write (k : Slot) (v : Int) (normal : (!wish d || wish c) && (!gain d || gain c))
        (allowed : clean c k) : Inv {s with cursor := some d,regs := s.regs.write k v} := by
      simp only [clean,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at allowed
      have same : Light (s.regs.write k v) ↔ Light s.regs := by simp [Light,Store.read_write,Ne.symm allowed.1.1]
      refine ⟨?_,fun x m => ⟨(stk x m).1,fun g => same.mpr ((stk x m).2 g)⟩,?_⟩
      · intro set
        apply same.mpr
        rcases allowed.1.2 with ne|hit
        · exact clear (by simpa [Store.read_write,Ne.symm ne] using set)
        · exact here.2 hit
      · rintro _ ⟨⟩
        have atD := (next d (Bool.and_eq_true_iff.mp normal).1 (Bool.and_eq_true_iff.mp normal).2).2.2 d rfl
        refine ⟨fun hd => ?_,fun g => same.mpr (atD.2 g)⟩
        have w := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp normal).1).resolve_left (by simp [hd])
        have pair := allowed.2.resolve_left (by simp [w])
        simpa [guardExpr,Expr.eval,Store.read_write,Ne.symm pair.1,Ne.symm pair.2] using atD.1 hd
    revert pass
    apply execute_cases (motive := fun o _ u => safe c o → Inv u) act
    all_goals intros; try exact reset
    all_goals try rename_i a; exact write _ _ (Bool.and_eq_true_iff.mp a).1 (Bool.and_eq_true_iff.mp a).2
    all_goals try rename_i a; exact next _ (Bool.and_eq_true_iff.mp a).1 (Bool.and_eq_true_iff.mp a).2
    case set =>
      rename_i k e ok
      rcases Bool.or_eq_true_iff.mp ok with grant|ordinary
      · simp at grant
        obtain ⟨⟨rfl,rfl⟩,off⟩ := grant
        have light : Light (s.regs.write ⟨.g,30⟩ 1) := by simp [Light,Store.read_write]
        exact ⟨fun _ => light,fun x m => ⟨(stk x m).1,fun _ => light⟩,by
          rintro _ ⟨⟩; exact ⟨by simp [off],fun _ => light⟩⟩
      · exact write _ _ (Bool.and_eq_true_iff.mp ordinary).1 (Bool.and_eq_true_iff.mp ordinary).2
    case ret =>
      cases eq : s.stack with
      | nil => exact reset
      | cons x xs =>
        rw [eq] at stk
        have head := stk x (.head _)
        exact ⟨clear,fun y m => stk y (.tail _ m),by
          rintro _ ⟨⟩; exact ⟨fun w => by simp [w] at head,head.2⟩⟩
    case call =>
      rename_i sc j ok
      obtain ⟨⟨⟨dest,g⟩,back⟩,ret⟩ := (by simpa only [safe,Bool.and_eq_true] using ok :
        (((!wish ⟨sc,j⟩) = true ∧ (!gain ⟨sc,j⟩ || gain c) = true) ∧ (!wish d) = true) ∧
          (!gain d || gain c) = true)
      refine ⟨clear,?_,(next ⟨sc,j⟩ (by simp [dest]) g).2.2⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨back,(next d (by simp [back]) ret).2.2 d rfl |>.2⟩
      · exact stk x m
    case test =>
      rename_i e pc pass
      simp only [safe,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at pass
      obtain ⟨⟨⟨w,g⟩,off⟩,jump⟩ := pass
      split
      · rename_i hit
        refine ⟨clear,stk,?_⟩
        rintro _ ⟨⟩
        refine ⟨fun live => ?_,fun live => here.2 (g.resolve_left (by simp [live]))⟩
        rcases w with (no|inside)|rfl
        · simp [live] at no
        · exact here.1 inside
        · simpa using hit
      · rename_i miss
        refine ⟨clear,stk,?_⟩
        rintro _ ⟨⟩
        refine ⟨by simp [off],fun live => ?_⟩
        rcases jump with ((no|inside)|rfl)|rfl
        · simp [live] at no
        · exact here.2 inside
        · apply clear; simpa [zero,Expr.eval,truth] using miss
        · simpa [Light,zero,Expr.eval,truth] using miss
    all_goals
      rename_i pass
      exact next _ (Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mp pass).1))
        (Bool.and_eq_true_iff.mp pass).2

theorem clear_requires_light {p : Program} {s : State} {names : NameMode}
    (ok : audit p) (reach : Reachable p {names} s) :
    s.regs.read ⟨.g,6⟩ ≠ 0 → s.regs.read ⟨.g,30⟩ ≠ 0 :=
  (reach.invariant (P := Inv) (fun _ _ => preserve ok)
    (by simp [Inv,Clear,Stack,Store.read])).1

private def watch (k : Slot) := k.bank == .g && [13,30,40].contains k.index

private def binary (i : Nat) : List Store := [[(⟨.g,i⟩,0)],[(⟨.g,i⟩,1)]]

def seeds : Cursor → List Store
  | ⟨6429,144⟩ | ⟨6729,107⟩ => [[(⟨.g,2⟩,1),(⟨.g,32⟩,0)]]
  | ⟨6502,281⟩ => binary 40
  | ⟨2511,668⟩ => binary 13
  | ⟨5430,2489⟩ => [[(⟨.g,6⟩,0)],[(⟨.g,30⟩,1)]]
  | _ => []

private theorem single {r : Store} {k : Slot} {n : Int} (h : r.read k = n) :
    Agree [(k,n)] r := by
  intro j v m
  simp [List.lookup_cons] at m
  split at m <;> simp_all

/-- The two wish sites retain the dominating conjunction. The Yukine
clear implies the prior grant even across title returns. Never infer a
binary persistent value from an arbitrary imported store. -/
theorem seeds_sound {p : Program} {s : State} {names : NameMode} {c : Cursor}
    (ok : audit p && FlagBits.audit watch p) (reach : Reachable p {names} s)
    (pos : s.cursor = some c) (applies : seeds c ≠ []) :
    ∃ r ∈ seeds c, Agree r s.regs := by
  obtain ⟨check,bits⟩ := Bool.and_eq_true_iff.mp ok
  have inv := reach.invariant (P := Inv) (fun _ _ => preserve check)
    (by simp [Inv,Clear,Stack,Store.read])
  have light := FlagBits.binary bits reach
  have bit (i : Nat) (hi : watch ⟨.g,i⟩) : ∃ r ∈ binary i, Agree r s.regs := by
    rcases light _ hi with h|h
    · exact ⟨_,.head _,single h⟩
    · exact ⟨_,.tail _ (.head _),single h⟩
  have spend (inside : wish c) :
      Agree [(⟨.g,2⟩,1),(⟨.g,32⟩,0)] s.regs := by
    have h := (inv.2.2 c pos).1 inside
    simp [guardExpr,Expr.eval,truth] at h
    intro k v m
    simp only [List.lookup_cons] at m
    split at m
    · simp_all
    · exact single h.2 k v m
  unfold seeds at applies ⊢
  split at applies <;> simp_all only
  · exact ⟨_,.head _,spend rfl⟩
  · exact ⟨_,.head _,spend rfl⟩
  · exact bit 40 rfl
  · exact bit 13 rfl
  · by_cases h : s.regs.read ⟨.g,6⟩ = 0
    · exact ⟨_,.head _,single h⟩
    · exact ⟨_,.tail _ (.head _),single ((light ⟨.g,30⟩ rfl).resolve_left (inv.1 h))⟩
  · contradiction

end Progress

/-- Recheck every possible seed. The default certificate remains available
to callers starting in an arbitrary store. -/
def fresh (p : Program) (cs : Returns p) (idx : CardIndex) (tab : Index p idx)
    (cone : Cone p cs idx) (x : String) (c : Cursor) : Option (List String × Bool) := do
  let seeds := Progress.seeds c
  guard (!seeds.isEmpty && Progress.audit p && FlagBits.audit Progress.watch p)
  let cuts ← seeds.mapM (seeded p cs idx tab cone x c)
  return (cuts.flatMap Prod.fst,cuts.all Prod.snd)

theorem fresh_sound {p cs idx tab cone x c ds immediate} {s t : State} {m : Choices}
    {names : NameMode} {acts : List Action} {y : String}
    (ok : fresh p cs idx tab cone x c = some (ds,immediate)) (pos : s.cursor = some c)
    (reach : Reachable p {names} s) (valid : Admitted tab s m)
    (saved : (tab.get? c).isSome → EdgeDisplay.requiresSave idx c → EdgeDisplay.Restored p s m)
    (run : Epoch.sameRun.permits acts)
    (hit : mappedSegment p idx x y s m acts = some t) : y ∈ ds := by
  simp only [fresh,Option.bind_eq_bind,Option.bind_eq_some,replay_guard,Bool.and_eq_true,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨⟨live,check⟩,bits⟩,cuts,all,rfl,_⟩ := ok
  obtain ⟨r,mem,agr⟩ := Progress.seeds_sound (Bool.and_eq_true_iff.mpr ⟨check,bits⟩) reach pos
    (by simpa using live)
  have aux {l : List Store} {rs} (h : l.mapM (seeded p cs idx tab cone x c) = some rs)
      (m : r ∈ l) : y ∈ rs.flatMap Prod.fst := by
    induction l generalizing rs with
    | nil => contradiction
    | cons a l ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨d,b⟩,cut,rest,more,rfl⟩ := h
      simp only [List.flatMap_cons,List.mem_append]
      rcases List.mem_cons.mp m with rfl|later
      · exact .inl (seeded_sound agr cut pos rfl reach valid saved run hit)
      · exact .inr (ih more later)
  exact aux all mem

end Clannad.EdgeFlow
