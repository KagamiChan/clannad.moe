import Clannad.FlagBits
import Clannad.Verify.BadgeClaims
import Clannad.EndingFlow

namespace Clannad.Verify.Graduation

private def keys := [31,826,14,17,18,21,833,29,615]

private def localBit (k : Slot) := k.bank == .f && keys.contains k.index

private def watched (k : Slot) :=
  localBit k || (k.bank == .g && [52,58,59,57,61,60,63,51].contains k.index)

private def rows : List Nat → List Store
  | [] => [[]]
  | i::is => (rows is).flatMap fun r => [r.write ⟨.f,i⟩ 0,r.write ⟨.f,i⟩ 1]

private theorem cover {s : Store} (bits : FlagBits.Bits watched s) {is : List Nat} (sub : is ⊆ keys) :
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
  FlagBits.audit watched p && anchor c graduationStart 7369 && anchor c graduationEnd 8288 &&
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
  obtain ⟨r,mem,agree⟩ := cover (FlagBits.binary ok.1.1.1.1 reach) (List.Subset.refl keys)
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

/-- A single leg consumes the shared policy by cursor and visit number.
Only executing the archive write counts as a successful school transfer. -/
inductive Leg (p : Program) (tape : InputTape) (start : State) : VisitCounts → Bool → State → Prop where
  | beginRun : Leg p tape start {} false start
  | step {counts saved s pos a next t} : Leg p tape start counts saved s →
      s.cursor = some pos → a ≠ .interrupt → inputAt p tape counts pos = some (a,next) →
      transition p s a = some t →
      Leg p tape start next (saved || schoolTransfer p pos true) t

private theorem spanLeg {p tape start counts saved s pos n}
    (h : Leg p tape start counts saved s) (cur : s.cursor = some pos)
    (room : n ≤ p.narrationRoom pos) :
    Leg p tape start counts saved (s.afterNarrations pos n) := by
  induction n with
  | zero => simpa only [State.afterNarrations_zero cur] using h
  | succ n ih =>
    obtain ⟨line,serial,ins⟩ := PackedReplay.fetch p (show n < _ from room)
    have step := Leg.step (ih (Nat.le_of_succ_le room)) (pos := PackedReplay.offset pos n)
      rfl (a := .advance) (by decide) (next := counts) (by simp [inputAt,ins]) (PackedReplay.advance p s room)
    simpa [schoolTransfer,ins,show (Op.nar (some serial) == Op.set ⟨.g,63⟩ (.read ⟨.f,833⟩)) = false from rfl] using step

private structure Progress (p : Program) (tape : InputTape) (start : State) where
  counts : VisitCounts
  saved : Bool
  state : State
  valid : Leg p tape start counts saved state

def Arrives (p : Program) (tape : InputTape) (start : State) (goal : Option Cursor)
    (saved : Bool) (s : State) :=
  s.cursor = goal ∧ ∃ counts, Leg p tape start counts saved s

private def follow (p : Program) (tape : InputTape) (start : State) (goal : Option Cursor)
    (saved : Bool) : Option {s // Arrives p tape start goal saved s} := do
  let mut run : Progress p tape start := ⟨{},false,start,.beginRun⟩
  let mut fuel := RunProgress.start start.cursor start.stack
  repeat
    let ⟨counts,wrote,s,h⟩ := run
    if atGoal : s.cursor = goal then
      if hs : wrote = saved then return ⟨s,atGoal,counts,hs ▸ h⟩ else none
    match cur : s.cursor with
    | none => none
    | some pos =>
      let room := PackedReplay.before pos (atPC 7369) (p.narrationRoom pos)
      if room > 0 then
        run := ⟨counts,wrote,s.afterNarrations pos room,spanLeg h cur PackedReplay.before_le⟩
        fuel := fuel.skip room
        continue
      match inp : inputAt p tape counts pos with
      | none => none
      | some (a,next) =>
        if interrupted : a = .interrupt then none else
        match tr : transition p s a with
        | none => none
        | some t =>
          fuel ← fuel.input pos s.stack a t.cursor tape counts
          run := ⟨next,_,t,.step h cur interrupted inp tr⟩
  none

private structure Walk (p : Program) (start : State) where
  state : State
  seen : List Cursor
  finish : ∀ path, Tour p state seen path → Tour p start [] path

def tour (p : Program) (start : State) : Option {path // Tour p start [] path} := do
  let mut w : Walk p start := ⟨start,[],fun _ h => h⟩
  let mut fuel := RunProgress.start start.cursor start.stack
  repeat
    let ⟨s,seen,finish⟩ := w
    match cur : s.cursor with
    | none => none
    | some pos =>
      match fetch : p.fetch pos with
      | none => none
      | some i =>
        match op : i.op with
        | .menu .. =>
          if last : pos = atPC 8288 then return ⟨seen,finish seen (.stop cur fetch op last)⟩ else none
        | _ =>
          match tr : transition p s .advance with
          | none => none
          | some t =>
            fuel ← fuel.step pos s.stack .advance t.cursor false
            w := ⟨t,pos::seen,fun _ rest => finish _ (.step cur tr rest)⟩
  none

/-- The same policy restarts its visit counts on entry to AFTER STORY.
A transfer intervention instead contrasts the save milestone itself. -/
def Outcome (p : Program) (c : Catalog) (guest : GraduationEffect) (story : Bool)
    (schoolTape storyTape : InputTape) (start : State) (want : Bool) : Prop :=
  if guest == .schoolTransfer then
    story = false ∧ ∃ title, Arrives p schoolTape start none want title
  else
    ∃ init s path,
      (if story then init = start else ∃ title, Arrives p schoolTape start none true title ∧
        transition p title (.enter 1) = some init) ∧
      Arrives p storyTape init (some (atPC 7369)) false s ∧ Tour p s [] path ∧
      (guest.flags.all (fun (n,v) => s.regs.read ⟨.f,n⟩ == v)) = want ∧
      attends (fun n => s.regs.read ⟨.f,n⟩) guest = want ∧ present c path guest.card = want ∧
      (guest = .meiAndMisae → present c path companion = want)

def outcomeProof (p : Program) (c : Catalog) (guest : GraduationEffect) (story : Bool)
    (schoolTape storyTape : InputTape) (start : State) (want : Bool) :
    Option (PLift (Outcome p c guest story schoolTape storyTape start want)) := do
  guard (anchor c graduationStart 7369 && anchor c graduationEnd 8288 &&
    (sitesFor c guest.card).all plain && (guest != .meiAndMisae || (sitesFor c companion).all plain))
  if special : guest == .schoolTransfer then
    if school : story = false then
      let title ← follow p schoolTape start none want
      return ⟨by rw [Outcome,if_pos special]; exact ⟨school,title.val,title.property⟩⟩
    else none
  else
    let init ← (show Option {init : State // if story then init = start else
        ∃ title, Arrives p schoolTape start none true title ∧ transition p title (.enter 1) = some init} from do
      if hs : story then return ⟨start,by rw [if_pos hs]⟩
      else
        let title ← follow p schoolTape start none true
        match tr : transition p title.val (.enter 1) with
        | none => none
        | some t => return ⟨t,by rw [if_neg hs]; exact ⟨title.val,title.property,tr⟩⟩)
    let s ← follow p storyTape init.val (some (atPC 7369)) false
    let path ← tour p s.val
    if flags : guest.flags.all (fun (n,v) => s.val.regs.read ⟨.f,n⟩ == v) = want then
      if hit : attends (fun n => s.val.regs.read ⟨.f,n⟩) guest = want ∧ present c path.val guest.card = want then
        if mei : guest = .meiAndMisae → present c path.val companion = want then
          return ⟨by rw [Outcome,if_neg special]; exact
            ⟨init.val,s.val,path.val,init.property,s.property,path.property,flags,hit.1,hit.2,mei⟩⟩
        else none
      else none
    else none

private def Holds (visit : State × Nat) (m : Choices) :=
  visit ∈ m.current ∨ visit ∈ m.saved.getD [] ∨ visit ∈ m.loaded.getD []

private theorem provenance {p s m t last visit}
    (run : Recorded p s m t last) (mem : Holds visit last) :
    Holds visit m ∨ Reachable p s visit.1 := by
  induction run with
  | nil => exact .inl mem
  | @cons s a u m t last tr _ ih =>
    rcases ih mem with old | reach
    · have base := Reachable.refl (p := p) s
      unfold recordChoice at old
      split at old
      · exact .inl (.inr (.inl (by simpa [Holds] using old)))
      · simp only [Holds,List.mem_cons,or_assoc] at old
        exact old.elim (fun eq => .inr (eq.symm ▸ base)) Or.inl
      · split at old
        · exact .inl (old.elim Or.inl (fun x => x.elim Or.inl (fun y => .inr (.inr y))))
        · split at old
          · simp [Holds] at old
            exact .inl (old.imp_right Or.inl)
          · exact .inl old
      · exact .inl old
    · exact .inr (.cons (.act a tr) reach)

theorem visit_reachable {p initial s m story visit}
    (run : Recorded p initial {} s m)
    (mem : visit ∈ (if story = true then m.current else m.loaded.getD [])) :
    Reachable p initial visit.1 :=
  (provenance run (by split at mem; exact .inl mem; exact .inr (.inr mem) : Holds visit m)).resolve_left
    (by simp [Holds])

end Clannad.Verify.Graduation
