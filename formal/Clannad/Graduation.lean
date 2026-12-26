import Clannad.Verify.BadgeClaims
import Clannad.EndingFlow

namespace Clannad.Verify.Graduation

private def keys := [31,826,14,17,18,21,833,29,615]

private def localBit (k : Slot) := k.bank == .f && keys.contains k.index

private def watched (k : Slot) :=
  localBit k || (k.bank == .g && [52,58,59,57,61,60,63,51].contains k.index)

private def legal : Op → Bool
  | .set k e => !watched k || (match e with
      | .lit n => n == 0 || n == 1
      | .read src => watched src
      | _ => false)
  | .menu k _ | .dialog k | .nameCheck k .. => !watched k
  | _ => true

private def Bits (r : Store) := ∀ k, watched k = true → r.read k = 0 ∨ r.read k = 1

private theorem writing {r : Store} {k : Slot} {n : Int} (h : Bits r)
    (ok : watched k = true → n = 0 ∨ n = 1) : Bits (r.write k n) := by
  intro j mem; rw [Store.read_write]; split <;> subst_vars <;> first | exact ok mem | exact h _ mem

private theorem assign {r : Store} {k : Slot} {e : Expr} (h : Bits r)
    (ok : legal (.set k e) = true) : Bits (r.write k (e.eval r)) := by
  apply writing h
  intro mem
  cases e <;> simp [legal,mem,Expr.eval] at ok ⊢
  · exact ok
  · exact h _ ok

private theorem reset {r : Store} (h : Bits r) : Bits (r.filter (·.1.bank == .g)) := by
  intro k mem
  by_cases hg : k.bank == .g
  · simpa only [Store.read,Store.lookupFilter r (·.bank == .g) k,hg,if_true] using h k mem
  · simp only [Store.read,Store.lookupFilter r (·.bank == .g) k,hg,Bool.false_eq_true,if_false,Option.getD_none,true_or]

private theorem other {r : Store} {k : Slot} (h : Bits r) (off : (!watched k) = true)
    (n : Int) : Bits (r.write k n) := writing h fun on => by simp [on] at off

private theorem atTitle {p : Program} {s : State} (off : (!watched p.mode) = true)
    (h : Bits s.regs) : Bits (title p s).regs := by
  simp only [title,titleUpdate,← Array.foldl_toList]
  generalize p.promotions.toList = ps
  have init := reset h
  generalize s.regs.filter (·.1.bank == .g) = regs at *
  induction ps generalizing regs <;> simp only [List.foldl_cons,List.foldl_nil]
  · exact init
  · apply_assumption; split <;> first | exact init | exact other init off _

private def audit (p : Program) := !watched p.mode && p.checkExplicit (legal ·.op)

private theorem binary {p : Program} {names : NameMode} {s : State}
    (ok : audit p = true) (reach : Reachable p {names} s) : Bits s.regs := by
  refine reach.invariant (P := fun t => Bits t.regs) ?_ (fun _ _ => .inl rfl)
  obtain ⟨off,code⟩ := Bool.and_eq_true_iff.mp ok
  rintro t u ⟨a,act⟩ h
  cases pos : t.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at act
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at act
    split at act <;> cases act <;> exact reset h
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at act
    have pass := Program.checkExplicit_sound code (fun _ _ => rfl) f
    have exit := atTitle off h
    revert pass
    apply execute_cases (motive := fun op _ v => legal op = true → Bits v.regs) act <;> intros
    all_goals first
      | exact h
      | exact exit
      | apply assign h; assumption
      | apply other h; assumption
      | split <;> first | exact h | exact exit

private def rows : List Nat → List Store
  | [] => [[]]
  | i::is => (rows is).flatMap fun r => [r.write ⟨.f,i⟩ 0,r.write ⟨.f,i⟩ 1]

private theorem cover {s : Store} (bits : Bits s) {is : List Nat} (sub : is ⊆ keys) :
    ∃ r ∈ rows is, ∀ i ∈ is, s.read ⟨.f,i⟩ = r.read ⟨.f,i⟩ := by
  induction is with
  | nil => exact ⟨[],by simp [rows],by simp⟩
  | cons i is ih =>
    obtain ⟨r,m,h⟩ := ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))
    have hi := bits ⟨.f,i⟩ (by simp [watched,localBit,sub (List.mem_cons_self i is)])
    refine ⟨r.write ⟨.f,i⟩ (s.read ⟨.f,i⟩),List.mem_flatMap.mpr ⟨r,m,?_⟩,?_⟩
    · rcases hi with eq | eq <;> simp [eq]
    intro j hj
    by_cases eq : j = i <;> simp [Store.read_write,eq]
    exact h j ((List.mem_cons.mp hj).resolve_left eq)

private def atPC (pc : Nat) : Cursor := ⟨6800,pc⟩

/-- Reverse chronological PCs up to, but excluding, the first menu. -/
inductive Tour (p : Program) : State → List Cursor → List Cursor → Prop where
  | stop {s seen c i k os} : s.cursor = some c → p.fetch c = some i →
      i.op = .menu k os → c = ⟨6800,8288⟩ → Tour p s seen seen
  | step {s t seen path c} : s.cursor = some c → transition p s .advance = some t →
      Tour p t (c::seen) path → Tour p s seen path

private abbrev Post := List Cursor → Store → Bool

/-- Push the whole quotient through each straight-line block once.
A test partitions it. Only writes disjoint from the invitation bits
are allowed between the ceremony start and its first menu. -/
private def walk (p : Program) (post : Post) :
    Nat → Nat → List Cursor → List Store → Bool
  | 0, _, _, _ => false
  | n+1, pc, seen, rs =>
    rs.isEmpty || (p.fetch (atPC pc)).any fun i =>
      let go := fun j => walk p post n j (atPC pc :: seen)
      match i.op with
      | .menu .. => pc == 8288 && rs.all (post seen)
      | .test e j => Ending.readsOnly localBit e &&
          go (pc+1) (rs.filter fun r => e.eval r != 0) && go j (rs.filter fun r => e.eval r == 0)
      | .go j => go j rs
      | .nar .. | .event .. => go (pc+1) rs
      | .set k _ => !localBit k && go (pc+1) rs
      | _ => false

private def Agree (s r : Store) := ∀ k, localBit k = true → s.read k = r.read k

private theorem walk_ok {p : Program} {post : Post} {n pc : Nat} {seen : List Cursor}
    {rs : List Store} {s : State} {r : Store} (ok : walk p post n pc seen rs = true)
    (pos : s.cursor = some (atPC pc)) (mem : r ∈ rs) (eq : Agree s.regs r) :
    ∃ path, Tour p s seen path ∧ post path r = true := by
  induction n generalizing s pc seen rs with
  | zero => contradiction
  | succ n ih =>
    have notEmpty : rs.isEmpty = false := by cases rs <;> simp_all
    cases fetch : p.fetch (atPC pc) <;> simp [walk,notEmpty,fetch] at ok
    rename_i i
    cases op : i.op <;> simp [op] at ok
    case menu => exact ⟨seen,.stop pos fetch op (by rw [ok.1]; rfl), ok.2 r mem⟩
    all_goals
      suffices step : ∃ t j us, transition p s .advance = some t ∧ t.cursor = some (atPC j) ∧
          r ∈ us ∧ Agree t.regs r ∧ walk p post n j (atPC pc::seen) us = true from by
        obtain ⟨t,j,us,a,cur,m,h,pass⟩ := step
        obtain ⟨path,tour,last⟩ := ih pass cur m h
        exact ⟨path,.step pos a tour,last⟩
    all_goals simp only [transition,pos,fetch,op,execute,Option.bind_eq_bind,Option.some_bind,
      Option.pure_def,Option.some.injEq]
    all_goals try exact ⟨_,_,rs,rfl,rfl,mem,eq,ok⟩
    case set k e =>
      refine ⟨_,pc+1,rs,rfl,rfl,mem,?_,ok.2⟩
      intro j hj
      have ne : j ≠ k := by rintro rfl; simp [hj] at ok
      simp [Store.read_write,ne,eq j hj]
    rw [Ending.eval_eq_on_reads eq ok.1.1]
    split
    · exact ⟨_,_,_,rfl,rfl,List.mem_filter.mpr ⟨mem,by assumption⟩,eq,ok.1.2⟩
    · exact ⟨_,_,_,rfl,rfl,List.mem_filter.mpr ⟨mem,by simp_all⟩,eq,ok.2⟩

open Guide

def companion := "after_story_1430"

private def guests : List GraduationEffect :=
  [.tomoyo,.twins,.meiAndMisae,.misae,.koukoSchool,.koukoStory]

private def plain (g : CardSite) :=
  g.prior.isNone && g.excludedChoices.isEmpty && g.site == ({cursor := g.site.cursor} : Observation)

private def anchor (c : Catalog) (id : String) (pc : Nat) :=
  match sitesFor c id with
  | #[g] => plain g && g.site.cursor == atPC pc
  | _ => false

def present (c : Catalog) (path : List Cursor) (id : String) :=
  (sitesFor c id).any fun g => path.contains g.site.cursor

/-- The group flags isolate a contribution. Attendance also counts an
invitation via the other route, including simultaneous invitations. -/
def attends (read : Nat → Int) : GraduationEffect → Bool
  | .tomoyo => read 31 == 1 && read 826 == 1
  | .twins => read 14 == 1
  | .misae | .meiAndMisae => read 21 == 1 || read 833 == 1
  | .koukoStory | .koukoSchool => read 29 == 1 || read 615 == 1
  | .schoolTransfer => true

private def roster (c : Catalog) (path : List Cursor) (read : Nat → Int) :=
  (present c path companion == (read 17 == 1 && read 18 == 0)) &&
    guests.all fun g =>
      let hit := present c path g.card
      hit == attends read g && (!(g.flags.all fun (i,v) => read i == v) ||
        (hit && (g != .meiAndMisae || present c path companion)))

private def view (s : Store) (i : Nat) := if i ∈ keys then s.read ⟨.f,i⟩ else 0

def check (p : Program) (c : Catalog) :=
  audit p && anchor c graduationStart 7369 && anchor c graduationEnd 8288 &&
    (companion :: guests.map (·.card)).all (fun id => (sitesFor c id).all plain) &&
    walk p (fun path r => roster c path (view r)) 920 7369 [] (rows keys)

theorem check_sound {p : Program} {c : Catalog} {s : State} {names : NameMode}
    (ok : check p c = true) (reach : Reachable p {names} s)
    (pos : s.cursor = some ⟨6800,7369⟩) :
    ∃ path, Tour p s [] path ∧
      present c path companion = (s.regs.read ⟨.f,17⟩ == 1 && s.regs.read ⟨.f,18⟩ == 0) ∧
      ∀ g : GraduationEffect, g ≠ .schoolTransfer →
        present c path g.card = attends (fun i => s.regs.read ⟨.f,i⟩) g ∧
        ((g.flags.all fun (i,v) => s.regs.read ⟨.f,i⟩ == v) = true →
          present c path g.card = true ∧ (g = .meiAndMisae → present c path companion = true)) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨r,mem,agree⟩ := cover (binary ok.1.1.1.1 reach) (List.Subset.refl keys)
  have eq : Agree s.regs r := by rintro ⟨b,i⟩ h; simp [localBit] at h; rw [h.1]; exact agree i h.2
  obtain ⟨path,tour,pass⟩ := walk_ok ok.2 pos mem eq
  have same : view r = view s.regs := by funext i; unfold view; split <;> first | rfl | exact (agree i (by assumption)).symm
  rw [same] at pass
  obtain ⟨mei,all⟩ := Bool.and_eq_true_iff.mp pass
  refine ⟨path,tour,by simpa [view,keys] using eq_of_beq mei,?_⟩
  intro g ne
  have hg : g ∈ guests := by cases g <;> first | contradiction | decide
  have h := List.all_eq_true.mp all g hg
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  refine ⟨h.1.trans (by cases g <;> rfl),?_⟩
  intro invited
  rcases h.2 with off | ⟨hit,also⟩
  · cases g <;> simp [GraduationEffect.flags,view,keys] at off invited <;> simp_all
  exact ⟨hit,fun e => also.resolve_left (not_not_intro e)⟩

end Clannad.Verify.Graduation
