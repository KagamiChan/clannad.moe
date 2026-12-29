import Clannad.RoutePartition
import Clannad.SkipBypass
import Clannad.MenuPath
import Clannad.FlagBits

namespace Clannad.SkillPanels
open MenuPath

def slot (n : Nat) : Slot := ⟨.f,n⟩
def skills := [slot 100,slot 101,slot 103,slot 104]

/-- Independent physical inventory in play order. A missing menu or a
dropped skill column must not shrink the domain of the next panel. -/
structure Panel where
  pos : Cursor
  size : Nat
  regular : List Nat

def panels : List Panel := [
  ⟨⟨1001,0⟩,2,[0]⟩, ⟨⟨1002,4⟩,2,[0,1]⟩, ⟨⟨1003,31⟩,3,[0,1,2]⟩,
  ⟨⟨1004,113⟩,4,[0,1,2,3]⟩, ⟨⟨1005,41⟩,4,[0,1,2,3]⟩,
  ⟨⟨1006,12⟩,5,[0,1]⟩, ⟨⟨1008,3⟩,5,[0,3]⟩, ⟨⟨1009,13⟩,5,[0,1,3]⟩]

def Panel.last (q : Panel) := q.pos.scene == 1009

def mastered (r : Store) := (skills.filter fun k => r.read k == 2).length

def Panel.after (q : Panel) (r : Store) (i : Nat) : Store :=
  skills.map fun k =>
    let level := r.read k
    (k,if q.regular.contains i && skills[i]? == some k && level < 2 then level + 1 else level)

def Panel.retry (q : Panel) (r : Store) (i : Nat) :=
  if q.regular.contains i then !(q.last && i == 1) && skills[i]?.any (r.read · == 2)
  else q.size == 5 && i < skills.length

def initial : Store := skills.map (·,0)

-- Skip and retry preserve the input. One completed panel can add at most
-- one level. Forgetting the earlier choices overapproximates availability.
def extend (q : Panel) (rs : List Store) : List Store :=
  (rs.flatMap fun r => r :: q.regular.map (q.after r)).foldr List.insert []

theorem extend_complete {q : Panel} {r : Store} {rs : List Store} (mem : r ∈ rs) :
    r ∈ extend q rs ∧ ∀ i ∈ q.regular, q.after r i ∈ extend q rs := by
  have keep (xs : List Store) (x : Store) (h : x ∈ xs) : x ∈ xs.foldr List.insert [] := by
    induction xs <;> simp_all [List.mem_insert_iff] <;> exact h.imp_right (by assumption)
  exact ⟨keep _ _ (List.mem_flatMap.mpr ⟨r,mem,by simp⟩),fun i hi =>
    keep _ _ (List.mem_flatMap.mpr ⟨r,mem,List.mem_cons_of_mem _ (List.mem_map_of_mem _ hi)⟩)⟩

def watched (k : Slot) := [night,slot 111,slot 112,slot 114].contains k

def Panel.asset (q : Panel) (r : Store) (i : Nat) (slept : Int) : Option Nat :=
  if q.last && i == 1 then some 883682272
  else if q.last && i == 4 then some 4040166275
  else if q.regular.contains i && i == 1 && r.read (slot 101) == 1 then
    if q.pos.scene == 1006 then some (if slept == 1 then 2143226881 else 4033840047)
    else some (if slept == 1 then 4103820149 else 356298766)
  else none

def frame (r : Store) (last : Bool) : Store :=
  (slot 124,mastered r) :: (slot 125,truth (last && mastered r == 4)) :: r

def Panel.goal (q : Panel) (r : Store) (i : Nat) (slept : Int) : Goal :=
  { sites := if q.retry r i then [q.pos] else []
    levels := frame (q.after r i) q.last
    asset := q.asset r i slept }

def Panel.checkAll (q : Panel) (p : Program) (rs : List Store) :=
  rs.all fun r => (List.range q.size).all fun i => [0,1].all fun b =>
    check p q.pos (some i) ((night,b) :: frame r false) (q.goal r i b)

def agrees (r regs : Store) := r.all fun kv => regs.read kv.1 == kv.2

private theorem known {r regs : Store} (h : agrees r regs) : Knows r regs := by
  intro k hit
  cases e : r.lookup k with
  | none => simp [e] at hit
  | some v =>
    obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp e
    have mem : (k,v) ∈ r := by simp [eq]
    exact (show r.read k = v by simp [Store.read,e]).trans
      (eq_of_beq (List.all_eq_true.mp h _ mem)).symm

theorem panel_sound {q : Panel} {p : Program} {rs : List Store} {s : State} {names : NameMode}
    (audit : FlagBits.audit watched p) (reach : Reachable p {names} s)
    (ok : q.checkAll p rs) (cur : s.cursor = some q.pos) (caller : s.stack ≠ [])
    {r : Store} (mem : r ∈ rs) (pre : agrees (frame r false) s.regs)
    {i : Nat} (opt : i < q.size) :
    Reaches p s (some i) (q.goal r i (s.regs.read night)) := by
  have bit := FlagBits.binary audit reach night (by decide)
  simp only [Panel.checkAll,List.all_eq_true,List.mem_range] at ok
  exact check_sound (ok r mem i opt _ (by simpa using bit)) cur
    (known (by simpa [agrees] using pre)) (fun _ => caller)

/-- The first gate skips only if neither preceding prank was taken.
The last one goes straight to the bread scene when F114 is clear. -/
def gates (last : Bool) := if last then [slot 114] else [slot 111,slot 112]

def gateGoal (pos : Cursor) (last : Bool) (r : Store) : Goal :=
  if (gates last).any (r.read · == 1) then {sites := [pos]}
  else {sites := [], asset := if last then some 4040166275 else none}

def gate (p : Program) (src pos : Cursor) (last : Bool) :=
  (rows (gates last)).all fun r => check p src none r (gateGoal pos last r)

theorem gate_sound {p : Program} {src pos : Cursor} {last : Bool} {names : NameMode} {s : State}
    (audit : FlagBits.audit watched p) (reach : Reachable p {names} s)
    (ok : gate p src pos last) (cur : s.cursor = some src) (caller : s.stack ≠ []) :
    Reaches p s none (gateGoal pos last s.regs) := by
  have bits : Binary (gates last) s.regs := by
    intro k mem
    apply FlagBits.binary audit reach
    cases last <;> simp [gates,watched] at mem ⊢ <;> rcases mem with rfl | rfl <;> simp
  have pass := List.all_eq_true.mp ok _ (image_mem bits)
  have same : (gates last).any ((image (gates last) s.regs).read · == 1) =
      (gates last).any (s.regs.read · == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun k => and_congr_right fun mem => by rw [image_read mem]
  unfold gateGoal at pass ⊢
  rw [same] at pass
  exact check_sound pass cur (known_image _ _) (fun _ => caller)

/-- A skipped panel and any number of failed attempts add no level.
A completed visit can train just one of that panel's regular skills. -/
inductive Before : List Panel → Store → Prop where
  | start : Before [] initial
  | skip {qs r} (q) : Before qs r → Before (qs ++ [q]) r
  | train {qs r q i} : Before qs r → i ∈ q.regular → Before (qs ++ [q]) (q.after r i)

def frontier (qs : List Panel) : List Store := qs.foldl (fun rs q => extend q rs) [initial]

theorem before_mem {qs : List Panel} {r : Store} (hist : Before qs r) : r ∈ frontier qs := by
  induction hist with
  | start => simp [frontier]
  | skip q _ ih => simpa [frontier] using (extend_complete (q := q) ih).1
  | train _ hi ih => simpa [frontier] using (extend_complete ih).2 _ hi

/-- Prove the flag-producing arms independently of any sampled history.
For F114 the earlier choice enters a helper before displaying its menu. -/
def sources (p : Program) :=
  check p ⟨5418,218⟩ (some 0) [] {sites := [],levels := [(night,1)]} &&
  check p ⟨5418,218⟩ (some 1) [(night,0)] {sites := [],levels := [(night,0)]} &&
  check p ⟨1004,107⟩ (some 0) [] {sites := [⟨1004,113⟩],levels := [(slot 111,1)]} &&
  check p ⟨1004,107⟩ (some 1) [(slot 111,0)] {sites := [],levels := [(slot 111,0)]} &&
  check p ⟨1005,0⟩ none [(slot 111,0),(slot 112,0)] {sites := [],levels := [(slot 112,0)]} &&
  check p ⟨1428,1092⟩ (some 0) [] {sites := [⟨1428,1094⟩]} &&
  (p.fetch ⟨1428,1094⟩).any (·.op == .call 1008 0) &&
  check p ⟨1008,0⟩ none [] {sites := [⟨1008,3⟩],levels := [(slot 114,1)]} &&
  check p ⟨1428,1092⟩ (some 1) [(slot 114,0)] {sites := [⟨1428,1102⟩],levels := [(slot 114,0)]}

theorem mem_before {qs : List Panel} {r : Store} (mem : r ∈ frontier qs) : Before qs r := by
  suffices ∀ xs : List Panel, ∀ v ∈ frontier xs.reverse, Before xs.reverse v by
    simpa using this qs.reverse r (by simpa)
  intro xs
  induction xs with
  | nil => simp [frontier]; exact .start
  | cons q xs ih =>
    intro r mem
    simp only [List.reverse_cons] at mem ⊢
    have aux (xs : List Store) : r ∈ xs.foldr List.insert [] → r ∈ xs := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons,List.mem_insert_iff,List.mem_cons]
        exact Or.imp_right ih
    have h : r ∈ extend q (frontier xs.reverse) := by simpa [frontier] using mem
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp (aux _ h)
    rcases List.mem_cons.mp h with rfl|more
    · exact .skip _ (ih _ hv)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp more
    exact .train (ih _ hv) hi

namespace Itinerary
open Verify Solver Verify.EventNecessity Verify.SkipBypass

def spec : Spec := {menu := "", causes := ⟨{}⟩, watch := [], targets := [], keys := [100,101,103,104,124,125,502], priorKeys := []}

def sites : List (Cursor × Nat) := (panels.enum.map fun (i,q) => (q.pos,i)) ++ [(⟨1006,0⟩,5),(⟨1009,2⟩,7)]

abbrev Index := List (Nat × Nat × List Store)

def index (g : Graph) : Index :=
  sites.map fun (c,n) => (g.vertex c,n,frontier (panels.take n))

structure Mark where
  point : Point
  phase : Nat := 0
  expected : Store := initial
  deriving DecidableEq, Hashable

/-- The ghost score follows panel answers independently of VM register
writes. A retry stays on its panel. Skips can only move forward. -/
def update (g : Graph) (idx : Index) (x : Mark) (y : Point) : Mark := Id.run do
  let some (_,n,_) := idx.find? (·.1 == x.point.pc) | return {x with point := y}
  let some q := panels[n]? | return {x with point := y}
  if x.point.pc != g.vertex q.pos then return ⟨y,n,x.expected⟩
  let i := (y.vs.read ⟨.f,1089⟩).toNat
  return ⟨y,if q.retry x.expected i then n else n+1,q.after x.expected i⟩

def good (idx : Index) (x : Mark) :=
  idx.all fun (pc,n,rs) => x.point.pc != pc ||
    (x.phase <= n && !x.point.stack.isEmpty && rs.contains x.expected &&
     (frame x.expected false).all fun (k,v) => x.point.vs.lookup k == some v)

def scan (g : Graph) (idx : Index) (live : Array Bool) :
    Nat → List Mark → Std.HashSet Mark → Bool
  | 0, _, _ => false
  | _+1, [], _ => true
  | n+1, x::xs, seen =>
    if seen.contains x || !active g live x.point then scan g idx live n xs seen
    else if !good idx x then false
    else scan g idx live n ((expand g spec x.point).map (update g idx x) ++ xs) (seen.insert x)

def goals (g : Graph) := (sites.map fun z => g.vertex z.1).toArray

def check (p : Program) (g : Graph) :=
  let live := predecessors g (goals g)
  layout p g && mask g (goals g) live &&
    scan g (index g) live 3000000 ((roots g p spec).map fun point => {point}) {}

variable {g : Graph} {idx : Index} {live : Array Bool} {p : Program} {s : State}

private theorem closed {fuel todo seen} (ok : scan g idx live fuel todo seen) :
    ∃ P : Mark → Prop, (∀ x ∈ todo, P x) ∧ ∀ x, P x →
      x ∈ seen ∨ active g live x.point = false ∨
      (good idx x ∧ ∀ y ∈ expand g spec x.point, P (update g idx x y)) := by
  induction fuel generalizing todo seen with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => exact ⟨fun _ => False,by simp,by simp⟩
    | cons x xs =>
      rw [scan] at ok
      split at ok
      · rename_i skip
        obtain ⟨P,base,step⟩ := ih ok
        refine ⟨fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (base y),?_⟩
        rintro y (rfl|h)
        · simp [← Std.HashSet.mem_iff_contains] at skip
          exact skip.imp_right Or.inl
        exact (step y h).imp_right fun d => d.imp_right fun b => ⟨b.1,fun z hz => .inr (b.2 z hz)⟩
      split at ok
      · contradiction
      rename_i pass
      simp at pass
      obtain ⟨P,base,step⟩ := ih ok
      have valid := And.intro pass (show ∀ y ∈ expand g spec x.point,
          update g idx x y = x ∨ P (update g idx x y) from fun y m =>
        .inr (base _ (List.mem_append_left _ (List.mem_map_of_mem _ m))))
      refine ⟨fun y => y = x ∨ P y,fun y hy =>
        (List.mem_cons.mp hy).imp_right (fun h => base y (List.mem_append_right _ h)),?_⟩
      rintro y (rfl|h)
      · exact .inr (.inr valid)
      rcases step y h with mem|rest
      · rcases Std.HashSet.mem_insert.mp mem with eq|old
        · cases eq_of_beq eq
          exact .inr (.inr valid)
        exact .inl old
      exact .inr (rest.imp_right fun b => ⟨b.1,fun z hz => .inr (b.2 z hz)⟩)

private theorem point_update (x : Mark) (y : Point) :
    (update g idx x y).point = y := by
  simp [update]
  repeat' first | split | rfl

theorem sound {names : NameMode} {c : Cursor} {n : Nat}
    (ok : check p g) (reach : Reachable p {names} s) (pos : s.cursor = some c)
    (site : (c,n) ∈ sites) :
    s.stack ≠ [] ∧ ∃ r, Before (panels.take n) r ∧ agrees (frame r false) s.regs := by
  let live := predecessors g (goals g)
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨layoutOK,maskOK⟩,scanOK⟩ := ok
  obtain ⟨P,base,step⟩ := closed scanOK
  have inv : s.cursor = none ∨ Dead g live s ∨
      ∃ x, P x ∧ Models g spec x.point s [] [] := by
    refine reach.invariant (P := fun t => t.cursor = none ∨ Dead g live t ∨
      ∃ x, P x ∧ Models g spec x.point t [] []) ?_ (.inl rfl)
    rintro u v ⟨a,run⟩ ih
    cases cur : u.cursor with
    | none =>
      cases a <;> simp [transition,cur,enterTitle] at run
      rename_i i
      cases e : p.entries[i]? <;> simp [e,guard] at run
      rename_i ent
      split at run <;> cases run
      have mem : ent ∈ p.entries.toList := by simpa using Array.mem_of_getElem? e
      exact .inr (.inr ⟨_,base _ (List.mem_map_of_mem _ (List.mem_map_of_mem _ mem)),
        rfl,rfl,RouteExclusion.initial spec.keys u.regs,by simp [HistoryOK,spec],rfl⟩)
    | some d =>
      have inside : u.cursor.isSome := by simp [cur]
      rcases ih with h|dead|⟨x,hx,m⟩
      · simp [cur] at h
      · exact .inr (.inl (dead_step layoutOK maskOK dead inside run))
      rcases step x hx with old|off|⟨_,more⟩
      · simp at old
      · exact .inr (.inl (dead_step layoutOK maskOK (inactive m off) inside run))
      cases stay : v.cursor with
      | none => exact .inl rfl
      | some d' =>
        have safe' : safe g spec x.point := by
          cases h : g.nodes[x.point.pc]? <;> simp [safe,spec,h]
        obtain ⟨y,hy,my⟩ := move layoutOK (by rfl) m safe' inside run (by simp [stay])
        have model : Models g spec y v [] [] :=
          ⟨my.1,my.2.1,my.2.2.1,by simp [HistoryOK,spec],my.2.2.2.2⟩
        rcases hy with rfl|mem
        · exact .inr (.inr ⟨_,hx,model⟩)
        exact .inr (.inr ⟨_,more y mem,by rw [point_update]; exact model⟩)
  have goal : g.vertex c ∈ goals g := by
    simpa [goals] using (List.mem_map_of_mem (fun z : Cursor × Nat => g.vertex z.1) site)
  rcases inv with h|dead|⟨x,hx,m⟩
  · simp [pos] at h
  · exact (onGoal maskOK goal dead pos).elim
  rcases step x hx with old|off|⟨valid,_⟩
  · simp at old
  · exact (onGoal maskOK goal (inactive m off) pos).elim
  have h := List.all_eq_true.mp valid _ (List.mem_map_of_mem _ site)
  have pc : x.point.pc = g.vertex c := by simpa [pos] using m.1
  simp only [pc,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem] at h
  refine ⟨fun empty => ?_,x.expected,mem_before h.1.2,?_⟩
  · simpa [m.2.1,empty] using h.1.1.2
  apply List.all_eq_true.mpr
  intro kv mem
  exact beq_iff_eq.mpr (m.2.2.1 _ _ (eq_of_beq (List.all_eq_true.mp h.2 kv mem)))

end Itinerary

theorem panel_reachable {p : Program} {g : Solver.Graph} {s : State} {names : NameMode}
    {q : Panel} {n i : Nat} (cert : Itinerary.check p g) (audit : FlagBits.audit watched p)
    (reach : Reachable p {names} s) (pos : s.cursor = some q.pos) (site : (q.pos,n) ∈ Itinerary.sites)
    (ok : q.checkAll p (frontier (panels.take n))) (opt : i < q.size) :
    ∃ r, Before (panels.take n) r ∧ agrees (frame r false) s.regs ∧
      Reaches p s (some i) (q.goal r i (s.regs.read night)) := by
  obtain ⟨caller,r,h,pre⟩ := Itinerary.sound cert reach pos site
  exact ⟨r,h,pre,panel_sound audit reach ok pos caller (before_mem h) pre opt⟩

theorem gate_reachable {p : Program} {g : Solver.Graph} {s : State} {names : NameMode}
    {src dst : Cursor} {last : Bool} {n : Nat} (cert : Itinerary.check p g)
    (audit : FlagBits.audit watched p) (reach : Reachable p {names} s)
    (pos : s.cursor = some src) (site : (src,n) ∈ Itinerary.sites) (ok : gate p src dst last) :
    Reaches p s none (gateGoal dst last s.regs) :=
  gate_sound audit reach ok pos (Itinerary.sound cert reach pos site).1

namespace April23
open Verify.RoutePartition

def header : Cursor := ⟨1003,31⟩
def callers : List Cursor := [⟨423,292⟩,⟨6423,438⟩]
def joins : List Cursor := [⟨423,302⟩,⟨6423,461⟩]
def scope := (Expr.bin .eq (.read (slot 410)) (.lit 1),false)
def regs : Store := [(slot 410,0)]
def exits : List Nat := [1,2]

def verifyExits (p : Program) :=
  (exits.all fun j => check p header (some j) regs {sites := [], levels := regs}) &&
  (callers.all fun c => check p c none regs {sites := joins, levels := regs}) &&
  joins.all fun c => (p.fetch c).any fun i => i.op matches .event .. | .ret

private theorem retreatAuto {p : Program} {u v : State} {bs need} {d : Verify.RoutePartition.Goal}
    (path : Auto p bs need u v) (endWin : ∀ m, Win p d (v,m)) (m : Choices) :
    Win p d (u,m) := by
  induction path generalizing m with
  | done => exact endWin m
  | @more s t _ _ _ step _ ih =>
    refine .back (a := .advance) ⟨?_,step,rfl⟩ (ih endWin (recordChoice p m s .advance))
    cases h : s.cursor <;> simp [transition,h,enterTitle] at step ⊢

def cards (id : String) : Verify.RoutePartition.Goal :=
  (joins.map fun c => ({id,site := {cursor := c,scope := some scope}} : CardSite)).toArray

/-- No iteration counter or bound. Both direct exits work at every
occurrence, even after an arbitrary finite sequence of MAX retries. -/
theorem free_exit {p : Program} {s : State} {j : Nat} {c : Cursor}
    (ok : verifyExits p) (pos : s.cursor = some header) (active : s.regs.read (slot 410) = 0)
    (caller : s.stack.head? = some c) (src : c ∈ callers) (opt : j ∈ exits)
    (id : String) (m : Choices) :
    ∃ t, Edge p (s,m) (.choose j) (t,recordChoice p m s (.choose j)) ∧
      Win p (cards id) (t,recordChoice p m s (.choose j)) := by
  obtain ⟨⟨arms,after⟩,last⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨t,u,step,path,ret,level⟩ := check_sound (List.all_eq_true.mp arms j opt) pos
    (known (by simp [agrees,regs,active])) (fun _ h => by simp [h] at caller)
  simp [caller,regs] at ret level
  obtain ⟨w,v,eq,suffix,hit,live⟩ := check_sound (List.all_eq_true.mp after c src) ret.1
    (known (by simp [agrees,regs,level])) (by simp [joins])
  simp [regs,show joins.isEmpty = false from rfl] at hit live eq
  refine ⟨t,⟨by simp [pos],step,rfl⟩,retreatAuto path (fun mem =>
    retreatAuto (eq ▸ suffix : Auto p [] none u v) ?_ mem) _⟩
  obtain ⟨dst,memDst,endPos⟩ := hit.1
  have can : ∃ z, transition p v .advance = some z := by
    have op := List.all_eq_true.mp last _ memDst
    cases f : p.fetch dst <;> simp [f] at op
    split at op <;> try contradiction
    all_goals rename_i h <;> cases st : v.stack <;> simp [transition,execute,f,endPos,h,st]
  refine fun m => .finish (a := .advance) (y := (can.choose,recordChoice p m v .advance))
    ⟨by simp [endPos],can.choose_spec,rfl⟩ ?_
  simpa [Verify.RoutePartition.hit,cards,← Array.any_toList,CardSite.matches,Observation.matches,
    scope,allowsHistory,endPos,Expr.eval,live,truth,List.any_eq_true] using memDst

def maxRegs := (slot 100, (2 : Int)) :: regs
def retry := ({sites := [header], levels := maxRegs} : MenuPath.Goal)

/-- A retry preserves the full caller stack and both observations required
to repeat the argument. No assumption that the player eventually exits. -/
theorem retry_closed {p : Program} {s : State}
    (ok : check p header (some 0) maxRegs retry) (pos : s.cursor = some header)
    (active : agrees maxRegs s.regs) :
    ∃ t u, transition p s (.choose 0) = some t ∧ Auto p [] none t u ∧
      u.cursor = some header ∧ u.stack = s.stack ∧ agrees maxRegs u.regs := by
  obtain ⟨t,u,step,path,back,levels⟩ := check_sound ok pos (known active) (by simp [retry])
  simp [retry] at back
  exact ⟨t,u,step,path,back.1,back.2,
    List.all_eq_true.mpr fun x h => beq_iff_eq.mpr (levels x h)⟩

end April23
end Clannad.SkillPanels
