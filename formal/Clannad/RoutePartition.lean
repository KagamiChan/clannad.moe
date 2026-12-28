import Clannad.RouteDeadline
import Clannad.RouteExclusion
import Clannad.KleeneLoop

namespace Clannad.Verify.RoutePartition
open EventNecessity KleeneLoop

/-- A point retains the entire VM and the card history, including the loaded
school block. Title has no outgoing edges, even after an interrupt. -/
abbrev Point := State × Choices
abbrev Goal := Array CardSite

def hit (d : Goal) (x : Point) (a : Action) :=
  d.any (·.matches x.1 a x.2)

def Edge (p : Program) (x : Point) (a : Action) (y : Point) :=
  x.1.cursor.isSome = true ∧ transition p x.1 a = some y.1 ∧
    recordChoice p x.2 x.1 a = y.2

/-- Least backward cone. The final action must execute, including when it
returns to title. No assumption of termination is needed for retry loops. -/
inductive Win (p : Program) (d : Goal) : Point → Prop where
  | finish {x a y} : Edge p x a y → hit d x a → Win p d x
  | back {x a y} : Edge p x a y → Win p d y → Win p d x

def Keeps (p : Program) (d : Goal) (x : Point) (a : Action) :=
  ∃ y, Edge p x a y ∧ (hit d x a ∨ Win p d y)

def Trap (p : Program) (d : Goal) (C : Point → Prop) :=
  ∀ ⦃x a y⦄, C x → Edge p x a y → hit d x a = false ∧ C y

variable {p : Program} {d r : Goal} {x y : Point} {a : Action}

theorem backward : Win p d x ↔ ∃ b, Keeps p d x b :=
  ⟨fun w => match w with
    | .finish e h => ⟨_,_,e,.inl h⟩
    | .back e v => ⟨_,_,e,.inr v⟩,
   fun ⟨_,_,e,k⟩ => k.elim (.finish e) (.back e)⟩

theorem Trap.excludes {C : Point → Prop} (closed : Trap p d C) (inside : C x) :
    ¬ Win p d x := fun w => by
  induction w with
  | finish e h => exact Bool.noConfusion ((closed inside e).1.symm.trans h)
  | back e _ ih => exact ih (closed inside e).2

theorem exclusion : ¬ Win p d x ↔ ∃ C, C x ∧ Trap p d C :=
  ⟨fun no => ⟨fun u => ¬ Win p d u,no,fun _ _ _ h e =>
    ⟨Bool.eq_false_iff.mpr (fun yes => h (.finish e yes)),fun w => h (.back e w)⟩⟩,
   fun ⟨_,inside,closed⟩ => closed.excludes inside⟩

/-- Cofeasibility allows different suffixes, always from the very same
prefix. Commitment is relative to the specified set of competitors. -/
def Committed (p : Program) (d : Goal) (others : List Goal) (x : Point) :=
  Win p d x ∧ ∀ r ∈ others, ¬ Win p r x

theorem partition (others : List Goal) :
    (∃ C, C x ∧ Trap p d C) ∨ Committed p d others x ∨
      ∃ r ∈ others, Win p d x ∧ Win p r x :=
  (Classical.em (Win p d x)).elim
    (fun w => Or.inr ((Classical.em (∃ r ∈ others, Win p r x)).elim
      (fun ⟨r,m,v⟩ => .inr ⟨r,m,w,v⟩)
      (fun no => .inl ⟨w,fun r m v => no ⟨r,m,v⟩⟩)))
    (fun no => Or.inl (exclusion.mp no))

theorem retreat {xs : List Point} {R : Point → Point → Prop} (path : Walk R x xs y)
    (legal : ∀ ⦃u v⦄, R u v → ∃ b, Edge p u b v)
    (w : Win p d y) : Win p d x := by
  induction path with
  | nil => exact w
  | cons e _ ih => exact (legal e).elim fun _ step => .back step (ih w)

theorem Committed.persist {others : List Goal} {xs : List Point}
    (h : Committed p d others x) (path : Walk (fun u v => ∃ b, Edge p u b v) x xs y)
    (live : Win p d y) : Committed p d others y :=
  ⟨live,fun k m w => h.2 k m (retreat path (fun _ _ h => h) w)⟩

theorem derivative (step : Edge p x a y) :
    Keeps p d x a ↔ hit d x a ∨ Win p d y := by
  refine ⟨fun ⟨z,h,k⟩ => ?_, fun k => ⟨_,step,k⟩⟩
  exact (Prod.ext (Option.some.inj (h.2.1.symm.trans step.2.1)) (h.2.2.symm.trans step.2.2) : z = y) ▸ k

def Quiet (p : Program) (d : Goal) (u v : Point) :=
  ∃ b, Edge p u b v ∧ hit d u b = false

private theorem staysDead {xs : List Point} (path : Walk (Quiet p d) x xs y)
    (dead : ¬ Win p d x) : ∀ u ∈ x :: xs, ¬ Win p d u := by
  induction path with
  | nil => simpa
  | cons e _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨dead,ih (fun w => e.elim fun _ h => dead (.back h.1 w))⟩

/-- On any finite play segment before the first award, the last point
with a winning alternative is exactly the source of the first losing
edge. All prior points are live and the entire remaining suffix is dead. -/
theorem lastRecovery {xs : List Point} (path : Walk (Quiet p d) x xs y)
    (live : Win p d x) (dead : ¬ Win p d y) :
    ∃ before u v after bad good,
      x :: xs = before ++ u :: v :: after ∧
      (∀ t ∈ before, Win p d t) ∧ Edge p u bad v ∧ ¬ Keeps p d u bad ∧
      good ≠ bad ∧ Keeps p d u good ∧ (∀ t ∈ v :: after, ¬ Win p d t) := by
  induction path with
  | nil => exact False.elim (dead live)
  | @cons u v z tail e rest ih =>
    exact (Classical.em (Win p d v)).elim
      (fun w => (match ih w dead with
        | ⟨pre,i,j,post,b,g,eq,prior,h⟩ =>
          ⟨u::pre,i,j,post,b,g,congrArg (u :: ·) eq,List.forall_mem_cons.mpr ⟨live,prior⟩,h⟩))
      (fun no => match e, backward.mp live with
        | ⟨b,step,quiet⟩, ⟨g,yes⟩ =>
          let lost : ¬ Keeps p d u b := fun k => ((derivative step).mp k).elim
            (fun h => Bool.noConfusion (quiet.symm.trans h)) no
          ⟨[],u,v,tail,b,g,rfl,fun _ m => False.elim (List.not_mem_nil _ m),
            step,lost,fun eq => lost (eq ▸ yes),yes,staysDead rest no⟩)

theorem Win.inside (w : Win p d x) : x.1.cursor.isSome := by
  cases w with
  | finish e _ | back e _ => exact e.1

/-- Extend the actual prefix, preserving every earlier menu choice.
Only the final observation may send the player back to title. -/
theorem Win.visit {start : State} {xs : History} (w : Win p d x)
    (run : Run p start xs x.1) :
    ∃ ys t b m, Run p start (ys ++ xs) t ∧ d.any (·.matches t b m) = true := by
  induction w generalizing xs with
  | finish _ h => exact ⟨[],_,_,_,run,h⟩
  | @back u b v e w ih =>
    have next := Run.snoc run e.1 e.2.1 w.inside
    obtain ⟨ys,t,a,m,path,h⟩ := ih next
    exact ⟨ys ++ (match b with | .choose i => [(u.1,i)] | _ => []),t,a,m,by
      rw [List.append_assoc]
      cases b <;> exact path,h⟩

variable {cat : Catalog} {ids : Array String} {src : String} {g : Solver.Graph}
  {e : Entry} {regs : Store} {names : NameMode} {xs : History}

abbrev start (e : Entry) (regs : Store) (names : NameMode) : State :=
  {names,cursor := some ⟨e.scene,0⟩,regs := regs.filter (·.1.bank == .g)}

private theorem reaches (run : Run p (start e regs names) xs x.1)
    (chosen : RouteExclusion.Chosen cat src xs)
    (w : Win p (ids.flatMap (sitesFor cat)) x) :
    ∃ ys t b m id card, Run p (start e regs names) ys t ∧ RouteExclusion.Chosen cat src ys ∧
      id ∈ ids ∧ card ∈ sitesFor cat id ∧ CardSite.matches card t b m := by
  obtain ⟨ys,t,b,m,path,h⟩ := w.visit run
  rw [← Array.toArray_toList ids, Array.flatMap_toArray] at h
  simp only [← Array.any_toList, Array.toList_toArray,List.any_eq_true,List.mem_flatMap,Array.mem_toList] at h
  exact match chosen,h with
  | ⟨u,i,old,pick⟩,⟨card,⟨id,dst,site⟩,seen⟩ =>
    ⟨_,_,_,_,_,_,path,⟨u,i,List.mem_append_right _ old,pick⟩,dst,site,seen⟩

theorem exit {srcs : List String} {hint : Cursor → List Nat}
    (ok : RouteExclusion.certifyExits p g cat srcs ids hint) (entry : e ∈ p.entries)
    (run : Run p (start e regs names) xs x.1) (mem : src ∈ srcs)
    (chosen : RouteExclusion.Chosen cat src xs) :
    ¬ Win p (ids.flatMap (sitesFor cat)) x := fun w => by
  obtain ⟨_,_,_,_,_,_,path,taken,dst,site,seen⟩ := reaches run chosen w
  exact RouteExclusion.certifyExits_sound ok entry path mem taken dst site
    (by simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at seen
        exact seen.1.1.1.1.1.1)

theorem commitCut (ok : RouteExclusion.certify p g cat src ids) (entry : e ∈ p.entries)
    (run : Run p (start e regs names) xs x.1) (chosen : RouteExclusion.Chosen cat src xs) :
    ¬ Win p (ids.flatMap (sitesFor cat)) x := fun w =>
  match reaches run chosen w with
  | ⟨_,_,_,m,_,_,path,taken,dst,site,seen⟩ =>
    Bool.noConfusion (seen.symm.trans (RouteExclusion.certify_sound m ok entry path taken dst site))

/-- The executable positive certificate uses the same memory as the menu.
An observed endpoint alone does not certify its final transition. -/
def finishes (p : Program) (d : Goal) (x : Point) (a : Action) (target : State) :=
  x.1.cursor.isSome && hit d x a && transition p x.1 a == some target

theorem finishes_sound {t : State} (ok : finishes p d x a t) : Keeps p d x a := by
  simp only [finishes,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨(t,recordChoice p x.2 x.1 a),⟨ok.1.1,ok.2,rfl⟩,.inl ok.1.2⟩

theorem pullback {s t : State} {m n : Choices} {as : List Action}
    (epoch : Epoch.sameRun.permits as)
    (path : withHistory p s m as = some (t,n)) (w : Keeps p d (t,n) a) :
    Keeps p d (s,m) (as.head?.getD a) := by
  induction as generalizing s m with
  | nil => exact (Option.some.inj path).symm ▸ w
  | cons b bs ih =>
    simp only [withHistory,Option.bind_eq_bind,Option.bind_eq_some] at path
    obtain ⟨u,step,rest⟩ := path
    simp [Epoch.permits] at epoch ih
    exact ⟨(u,recordChoice p m s b),⟨by cases h : s.cursor <;> cases b <;>
      simp [h,transition,enterTitle] at epoch step ⊢,step,rfl⟩,
      .inr (backward.mpr ⟨_,ih epoch.2 rest⟩)⟩

theorem firstAction {as : List Action} {last : Action}
    (first : as.head? = some a) (final : as.getLast? = some last) :
    as.dropLast.head?.getD last = a := by
  match as with
  | [] => contradiction
  | [_] => simp_all
  | _::_::_ => exact Option.some.inj first

open RouteDeadline

/-- A pending obligation is discharged only by an actual answer. The
second phase is the day-19 follow-up, never its day-18 alias. -/
def pending (q : Policy) (second : Bool) (xs : History) :=
  if second then q == .later && (history q xs).second else (history q xs).missed

def pays (q : Policy) (second : Bool) (s : State) : Action → Bool
  | .choose i =>
    if second then finishLater (s.cursor.getD default) (s.regs.read date) i
    else takeLater q (s.cursor.getD default) i
  | _ => false

variable {q : Policy} {second : Bool}

private theorem outstanding {s : State} {i : Nat}
    (due : pending q second xs) (no : pays q second s (.choose i) = false) :
    pending q second ((s,i)::xs) := by
  cases second <;> simp [pending,pays,history] at due no ⊢
  all_goals simp_all [RouteDeadline.observe]
  exact .inr (due.1 ▸ due.2)

/-- Exact residual cone after a miss. Reaching the later menu alone is
insufficient. Its paying edge must still admit a winning continuation
with the resulting registers, stack and history. Empty payment sets
give the two absolute last-chance cuts. -/
theorem recovery (ok : RouteDeadline.check p g q) (entry : e ∈ p.entries)
    (run : Run p (start e regs names) xs x.1) (due : pending q second xs)
    (bound : ∀ card ∈ d, card.site.cursor = q.goal) :
    Win p d x ↔ ∃ trace u b v,
      Walk (fun i j => ∃ a, Edge p i a j ∧ pays q second i.1 a = false) x trace u ∧
      Edge p u b v ∧ pays q second u.1 b ∧ Win p d v := by
  constructor
  · intro w
    induction w generalizing xs with
    | @finish u a v edge hitAt =>
      obtain ⟨i,m,h⟩ := Array.any_eq_true.mp hitAt
      have pos : u.1.cursor = some d[i].site.cursor := by
        simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at h
        exact h.1.1.1.1.1.1
      have clear := clear_sound ok entry regs names run
        (pos.trans (congrArg some (bound _ (Array.getElem_mem m))))
      cases second <;> cases q <;> simp_all [pending]
    | @back u a v edge w ih =>
      cases paid : pays q second u.1 a with
      | true => exact ⟨[],u,a,v,.nil _,edge,paid,w⟩
      | false =>
        exact match ih (.snoc run edge.1 edge.2.1 w.inside)
            (by cases a <;> first | exact due | exact outstanding due paid) with
          | ⟨ts,j,b,k,rest,h⟩ => ⟨v::ts,j,b,k,.cons ⟨a,edge,paid⟩ rest,h⟩
  · exact fun ⟨_,_,_,_,path,edge,_,w⟩ =>
      retreat path (fun _ _ ⟨b,h,_⟩ => ⟨b,h⟩) (.back edge w)

private def InEntry (p : Program) (s : State) :=
  s.cursor.isSome → ∃ e ∈ p.entries, ∃ regs names xs, Run p (start e regs names) xs s

private theorem fromTitle {s t : State} (title : s.cursor = none)
    (step : transition p s a = some t) : InEntry p t := by
  cases a <;> simp [transition,title,enterTitle,guard] at step
  simp only [Option.bind_eq_some,Option.some.injEq] at step
  exact match step with
    | ⟨e,h,_,_,eq⟩ => fun _ => ⟨e,Array.mem_of_getElem? h,s.regs,s.names,[],eq ▸ Run.nil⟩

private theorem entryRun {s : State} (reach : Reachable p {names} s) : InEntry p s :=
  reach.invariant (P := InEntry p) (fun u v edge prior => match edge with
    | .act _ step => match h : u.cursor with
      | none => fromTitle h step
      | some _ => fun hv => match prior (by simp [h]) with
        | ⟨e,m,r,n,_,path⟩ => ⟨e,m,r,n,_,.snoc path (by simp [h]) step hv⟩)
    (fun h => Bool.noConfusion h)

/-- A losing tape is never used as an impossibility certificate. Apply
the checked exit cone to the actual alternative at the replayed prefix. -/
theorem exitArm {srcs : List String} {hint : Cursor → List Nat} {i : Nat}
    (ok : RouteExclusion.certifyExits p g cat srcs ids hint) (mem : src ∈ srcs)
    (reach : Reachable p {names} x.1)
    (answer : hit (sitesFor cat src) x (.choose i))
    (clear : hit (ids.flatMap (sitesFor cat)) x (.choose i) = false) :
    ¬ Keeps p (ids.flatMap (sitesFor cat)) x (.choose i) := by
  rintro ⟨y,edge,yes | w⟩
  · exact Bool.noConfusion (clear.symm.trans yes)
  · exact match entryRun reach edge.1, Array.any_eq_true.mp answer with
    | ⟨_,entry,_,_,_,run⟩,⟨j,m,h⟩ =>
      exit ok entry (.snoc run edge.1 edge.2.1 w.inside) mem
        ⟨_,i,List.Mem.head _,_,Array.getElem_mem m,x.2,h⟩ w

/-- A complete positive certificate language, independent of corpus search.
Every member of the least cone has a finite, executable witness. -/
theorem exactCone :
    Win p d x ↔ ∃ as t n last target, Epoch.sameRun.permits as ∧
      withHistory p x.1 x.2 as = some (t,n) ∧ finishes p d (t,n) last target := by
  refine ⟨fun w => ?_,fun ⟨_,_,_,_,_,epoch,path,ok⟩ =>
    backward.mpr ⟨_,pullback epoch path (finishes_sound ok)⟩⟩
  induction w with
  | @finish u b v edge h =>
    exact ⟨[],_,_,b,v.1,rfl,rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨edge.1,h⟩,beq_iff_eq.mpr edge.2.1⟩⟩
  | @back u b v edge _ ih =>
    obtain ⟨as,t,n,last,target,epoch,path,h⟩ := ih
    refine ⟨b::as,t,n,last,target,?_,by simp [withHistory,edge.2.1,edge.2.2,path],h⟩
    cases b <;> simp [Epoch.permits] at epoch ⊢ <;> try exact epoch
    cases cur : u.1.cursor <;> simp [Edge,cur,transition] at edge
    obtain ⟨i,_,step⟩ := Option.bind_eq_some.mp edge.1
    cases op : i.op <;> simp [op,execute] at step

/-- At the first divergence of two live routes, either one answer still
keeps both possible, or every winning pair must split here. The latter
requires a closed losing region for at least one route on *each* arm.
Exclude actions that already collect either target from this pre-award law. -/
theorem split_iff (before : ∀ ⦃b v⦄, Edge p x b v → hit d x b = false ∧ hit r x b = false) :
    (∀ b c, Keeps p d x b → Keeps p r x c → b ≠ c) ↔
    ∀ ⦃b v⦄, Edge p x b v → ∃ C, C v ∧ (Trap p d C ∨ Trap p r C) := by
  constructor
  · intro split b v step
    exact (Classical.em (Win p d v)).elim
      (fun yes => match exclusion.mp (show ¬ Win p r v from fun w =>
          split b b ⟨_,step,.inr yes⟩ ⟨_,step,.inr w⟩ rfl) with
        | ⟨_,inside,trap⟩ => ⟨_,inside,.inr trap⟩)
      (fun no => match exclusion.mp no with
        | ⟨_,inside,trap⟩ => ⟨_,inside,.inl trap⟩)
  · rintro cut b _ ⟨v,step,h⟩ k rfl
    exact match cut step with
      | ⟨_,inside,.inl trap⟩ => trap.excludes inside
          (h.resolve_left (Bool.eq_false_iff.mp (before step).1))
      | ⟨_,inside,.inr trap⟩ => trap.excludes inside
          (((derivative step).mp k).resolve_left (Bool.eq_false_iff.mp (before step).2))

end Clannad.Verify.RoutePartition
