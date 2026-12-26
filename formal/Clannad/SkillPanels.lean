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

end Clannad.SkillPanels
