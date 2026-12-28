import Clannad.SchoolArchive
import Clannad.Graduation

namespace Clannad.Verify.SchoolGraduation
open Guide SchoolArchive GlobalInvariants

private def trigger : Cursor := ⟨7100,1350⟩
private def extra : Slot := ⟨.f,615⟩
private def watched (k : Slot) :=
  k == extra || pairs.any fun x => k == ⟨.f,x.1⟩ || k == ⟨.g,x.2⟩

private def line (sc pc : Nat) (i : Instr) :=
  let c : Cursor := ⟨sc,pc⟩
  if c == trigger then i.op == .set extra (.lit 1)
  else !zone true c || (sc == 6800 && pc < 14) || !i.op.destination.any watched

def frame (p : Program) :=
  FlagBits.audit watched p && (p.fetch trigger).any (·.op == .set extra (.lit 1)) &&
  checkProgramAt p line fun sc b n => sc != trigger.scene || trigger.pc < b || b+n ≤ trigger.pc

variable {p : Program} {s t u : State} {a : Action} {c : Cursor} {cs : List Cursor}

private theorem effect (ok : frame p) (pos : s.cursor = some c) (inZone : zone true c)
    (off : (c.scene == 6800 && c.pc < 14) = false)
    (step : transition p s a = some t) (stay : t.cursor.isSome)
    (k : Slot) (hk : watched k) :
    t.regs.read k = if c == trigger && k == extra then 1 else s.regs.read k := by
  cases f : p.fetch c <;> simp [transition,pos,f] at step
  have pass := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 (by
    intro sc b n j h lo hi ln ser
    simp [line,trigger,Op.destination] at * <;> omega) f
  simp only [line,inZone,off,Bool.not_true,Bool.false_or] at pass
  split at pass
  · cases a <;> simp [eq_of_beq pass,execute] at step <;> cases step <;>
      simp [Store.read_write,Expr.eval,show c = trigger from eq_of_beq (by assumption)]
  rw [if_neg (fun h => ‹(c == trigger) ≠ true› (Bool.and_eq_true_iff.mp h).1)]
  revert pass stay
  apply execute_cases (motive := fun op _ v => v.cursor.isSome →
    (!op.destination.any watched) → v.regs.read k = s.regs.read k) step <;> intros <;>
    try first | rfl | contradiction | (split <;> first | rfl | contradiction)
  case ret => split at * <;> first | contradiction | rfl
  all_goals simp only [Store.read_write]; split <;> first | rfl | subst_vars; simp_all [Op.destination]

private theorem scan (ok : frame p) (run : Story p u cs s) (k : Slot) (hk : watched k) :
    s.regs.read k = if trigger ∈ cs ∧ k = extra then 1 else u.regs.read k := by
  induction run
  · simp
  · rename_i _ pos z off step stay ih
    rw [effect ok pos z off step stay k hk, ih]
    by_cases eq : k = extra <;> simp [eq] <;> split <;> rename_i h <;>
      first | simp [h.symm] | simp [Ne.symm h]

/-- No school entry can reach the commit decision in the forbidden scope.
Each factor projects only the few registers needed by its branch guards. -/
private def spec (keys : List Nat) (bad : Expr) : EventNecessity.Entrance.Spec :=
  {observations := #[], picks := #[], prior := none, skipped := false, keys,
   scope := some (bad,true)}

open EventNecessity.Entrance in
private def excludes (p : Program) (g : Solver.Graph) (keys : List Nat) (bad : Expr) :=
  let goals := #[g.vertex ⟨6514,340⟩]
  let live := EventNecessity.predecessors g goals
  let d := spec keys bad
  (EventNecessity.Entrance.search p g goals d live).any (EventNecessity.Entrance.check p g goals d live)

open EventNecessity.Entrance in
private theorem excludes_sound {g keys bad xs} (ok : excludes p g keys bad)
    (pre : Prefix p s xs) (pos : s.cursor = some ⟨6514,340⟩) : bad.eval s.regs = 0 := by
  obtain ⟨e,entry,r,n,run⟩ := pre
  have miss : Miss p (spec keys bad) {names := n,cursor := some ⟨e.scene,0⟩, regs := r.filter (·.1.bank == .g)} xs s := by
    clear pos <;> induction run with
    | nil => exact .nil
    | snoc _ inside tr stay ih => exact .snoc {current := _} ih inside tr stay rfl (by simp [spec])
  simp only [excludes] at ok
  generalize EventNecessity.Entrance.search _ _ _ _ _ = fs at ok
  cases fs <;> simp only [Option.any] at ok <;> try contradiction
  apply Classical.byContradiction
  intro badScope
  obtain ⟨v,i,_,hit⟩ := EventNecessity.Entrance.check_sound ok entry r n miss pos (by simp)
    (by simp [spec,badScope])
  simp [spec,EventNecessity.Picked] at hit

private def bit (i : Nat) : Expr := .bin .eq (.read ⟨.f,i⟩) (.lit 1)
private def absent (i : Nat) : Expr := .bin .ne (.read ⟨.f,i⟩) (.lit 1)

private def april20 := Expr.bin .or (.bin .and (bit 611) (bit 610))
  (.bin .and (.bin .or (bit 613) (bit 831)) (absent 610))

private def april26 := Expr.bin .or (.bin .and (bit 21) (.bin .or (bit 18) (bit 23)))
  (.bin .or (.bin .and (.bin .or (bit 21) (bit 18)) (absent 17))
    (.bin .and (bit 17) (.bin .and (absent 18) (absent 21))))

def factors (p : Program) (g : Solver.Graph) :=
  excludes p g [610,611,612,613,831] april20 &&
  -- Preserve the menu result through both tests at the April 26 fork.
  excludes p g [17,18,21,23,1089] april26

def Binary (g : Nat → Int) := ∀ x ∈ pairs, g x.2 = 0 ∨ g x.2 = 1

/-- Necessary relations on accepted banks. No surjectivity of the full
fourteen-bit product is assumed. -/
def Image (g : Nat → Int) : Prop :=
  (g 55 = 1 → g 53 = 1) ∧ (g 54 = 1 → g 53 = 1) ∧
  (g 53 = 1 → g 62 ≠ 1) ∧ (g 55 = 1 → g 62 ≠ 1) ∧
  (g 60 = 1 → g 61 ≠ 1 ∧ g 50 ≠ 1) ∧
  (g 60 = 1 ∨ g 61 = 1 ↔ g 57 = 1)

theorem image_sound {graph r xs ev ids cards q} (ok : factors p graph)
    (accepted : Accepted p cards q r xs ev ids) (bank : Bank r s 0) :
    Image (fun i => s.regs.read ⟨.g,i⟩) := by
  obtain ⟨v,_,_,_,_,_,_,⟨w,pos,pre,same⟩,rfl,_⟩ := accepted
  have eq : ∀ x ∈ pairs, s.regs.read ⟨.g,x.2⟩ = w.regs.read ⟨.f,x.1⟩ :=
    fun x hx => Eq.trans (bank x hx) (same x hx)
  have h := excludes_sound (Bool.and_eq_true_iff.mp ok).1 pre pos
  have j := excludes_sound (Bool.and_eq_true_iff.mp ok).2 pre pos
  simp [april20,april26,bit,absent,Expr.eval,truth] at h j
  simp [pairs] at eq
  simp only [Image,eq]
  exact ⟨fun a => h.2 (fun no => (no a).elim),fun a => h.2 (fun _ => a),
    fun a b => h.1 b a,fun a b => h.1 b (h.2 (fun no => (no a).elim)),j.1,
    ⟨fun a => j.2.1 (fun no => a.resolve_left no),
      fun a => Classical.byCases (fun b => .inr b) (fun b => .inl (j.2.2 a b))⟩⟩

/-- A sufficient statistic for every ceremony. The two school sources of
Kouko (G51 with or without G60) merge before the story invitation. -/
structure Roster where
  tomoyo : Bool
  twins : Bool
  mei : Bool
  misae : Bool
  kouko : Bool
  deriving DecidableEq, Repr

def schoolRoster (g : Nat → Int) : Roster :=
  ⟨g 52 == 1 && g 58 == 1, g 59 == 1, g 57 == 1 && g 61 == 0,
   g 60 == 1 || g 63 == 1, g 51 == 1⟩

def Roster.invite (r : Roster) (story : Bool) : Roster := {r with kouko := r.kouko || story}

def Roster.guest (r : Roster) : GraduationEffect → Bool
  | .tomoyo => r.tomoyo
  | .twins => r.twins
  | .misae | .meiAndMisae => r.misae
  | .koukoStory | .koukoSchool => r.kouko
  | .schoolTransfer => true

theorem equivalent (g h : Nat → Int) :
    (∀ b, (schoolRoster g).invite b = (schoolRoster h).invite b) ↔ schoolRoster g = schoolRoster h :=
  ⟨fun all => by simpa only [Roster.invite,Bool.or_false] using all false,fun eq _ => by rw [eq]⟩

open Graduation in
def Matches (cat : Catalog) (path : List Cursor) (r : Roster) :=
  present cat path companion = r.mei ∧ ∀ guest : GraduationEffect, guest ≠ .schoolTransfer →
    present cat path guest.card = r.guest guest

private theorem projected (cat : Catalog) (path : List Cursor) {g : Nat → Int} {b : Bool}
    (agree : ∀ x ∈ pairs, s.regs.read ⟨.f,x.1⟩ = g x.2)
    (story : s.regs.read extra = truth b)
    (mei : Graduation.present cat path Graduation.companion =
      (s.regs.read ⟨.f,17⟩ == 1 && s.regs.read ⟨.f,18⟩ == 0))
    (guests : ∀ guest : GraduationEffect, guest ≠ .schoolTransfer →
      Graduation.present cat path guest.card = Graduation.attends (fun i => s.regs.read ⟨.f,i⟩) guest) :
    Matches cat path ((schoolRoster g).invite b) := by
  simp [pairs] at agree
  refine ⟨mei.trans (by simp [Roster.invite,schoolRoster,agree]),fun guest ne => (guests guest ne).trans ?_⟩
  cases guest <;> cases b <;> simp [Graduation.attends,schoolRoster,Roster.guest,Roster.invite,agree,
    show s.regs.read ⟨.f,615⟩ = _ from story,truth]

theorem frame_sound (ok : frame p) (run : Story p u cs s) (zero : u.regs.read extra = 0) :
    Same s.regs u.regs ∧ (∀ x ∈ pairs, s.regs.read ⟨.g,x.2⟩ = u.regs.read ⟨.g,x.2⟩) ∧
    s.regs.read extra = truth (cs.contains trigger) := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_⟩
  · have ne : ∀ y ∈ pairs, (⟨.f,y.1⟩ : Slot) ≠ extra := by decide
    exact (scan ok run ⟨.f,x.1⟩ (Bool.or_eq_true_iff.mpr (.inr
      (List.any_eq_true.mpr ⟨x,hx,by simp⟩)))).trans (if_neg fun h => ne x hx h.2)
  · exact (scan ok run ⟨.g,x.2⟩ (Bool.or_eq_true_iff.mpr (.inr
      (List.any_eq_true.mpr ⟨x,hx,by simp⟩)))).trans (if_neg fun h => by cases h.2)
  · simpa [truth,zero] using scan ok run extra (by decide)

variable {cards : List CardSite} {q : SkipBypass.Spec} {m : Choices} {es : FormulaEvents} {l : Log}

private theorem reachable (run : Session p cards q s m es l) : ∃ n, Reachable p {names := n} s := by
  induction run with
  | fresh n => exact ⟨n,.refl _⟩
  | step _ tr ih => exact ih.imp fun _ reach => reach.trans (.cons ⟨_,tr⟩ (.refl _))

/-- From a fresh title through arbitrary saves, refusals, interrupts and re-entries.
At the ceremony the loaded school history supplies every restored register.
Only this entry's execution of 7100:1350 can add a guest before the first menu. -/
theorem session_sound {cat school start gate graph}
    (archive : SchoolArchive.check p school start gate) (ok : frame p)
    (image : factors p graph) (roster : Graduation.check p cat)
    (run : Session p cards q s m es l) (pos : s.cursor = some ⟨6800,7369⟩) :
    let g := fun i => s.regs.read ⟨.g,i⟩
    ∃ r xs u cs path, Accepted p cards q r xs es.loaded l.loaded ∧ m.loaded = some xs ∧
      u.cursor = some ⟨6800,14⟩ ∧ Story p u cs s ∧ Bank r s 0 ∧ Same s.regs r ∧
      s.regs.read ⟨.f,615⟩ = truth (cs.contains ⟨7100,1350⟩) ∧ Binary g ∧ Image g ∧
      Graduation.Tour p s [] path ∧ Matches cat path ((schoolRoster g).invite (cs.contains ⟨7100,1350⟩)) := by
  obtain ⟨r,xs,accepted,loaded,u,pc,_,zero,same,_,bank,cs,story⟩ :=
    (after_sound (SchoolArchive.session_sound archive run).1 pos (by decide) (by decide)).2
  obtain ⟨kept,global,hit⟩ := frame_sound ok story zero
  have saved : Bank r s 0 := fun x hx => (global x hx).trans (bank x hx)
  have localEq : Same s.regs r := fun x hx => (kept x hx).trans (same x hx)
  obtain ⟨_,reach⟩ := reachable run
  obtain ⟨path,tour,mei,all⟩ := Graduation.check_sound roster reach pos
  have bits := FlagBits.binary (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 reach
  exact ⟨r,xs,u,cs,path,accepted,loaded,pc,story,saved,localEq,hit,
    fun x hx => bits ⟨.g,x.2⟩ (Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨x,hx,by simp⟩))),
    image_sound image accepted saved,
    tour,projected cat path (fun x hx => (localEq x hx).trans (saved x hx).symm) hit mei
      (fun guest ne => (all guest ne).1)⟩

open Graduation

private def prompt : Cursor := ⟨6514,348⟩
private def ceremony : Cursor := ⟨6800,7369⟩

/-- One school replay followed by one uninterrupted story entry. -/
def Round (p : Program) (school story : InputTape) (answer : Bool) (title offer visit : State)
    (path : List Cursor) :=
  ∃ init reply saved start,
    transition p title (.enter 0) = some init ∧ Arrives p school init (some prompt) false offer ∧
    transition p offer (.answer answer) = some reply ∧ Arrives p {} reply none answer saved ∧
    transition p saved (.enter 1) = some start ∧ Arrives p story start (some ceremony) false visit ∧
    Tour p visit [] path

/-- B and C use the same inputs apart from the overwrite dialog. -/
def Contrast (p : Program) (cat : Catalog) : Prop :=
  ∃ a ta school story b x paths exit c y last,
    Reachable p {} a ∧ a.cursor = some ⟨6514,340⟩ ∧ Arrives p {} a none true ta ∧
    Round p school story false ta b x paths ∧
    replay p x (List.replicate paths.length .advance ++ [.interrupt]) = some exit ∧
    Round p school story true exit c y last ∧ Same b.regs c.regs ∧
    Same x.regs a.regs ∧ Same y.regs c.regs ∧
    present cat paths GraduationEffect.twins.card = true ∧ present cat last GraduationEffect.twins.card = false

private def certify (o : Option State) : Option {t // o = some t} :=
  match o with
  | some t => some ⟨t,rfl⟩
  | none => none

local instance sameFields (r t : Store) : Decidable (Same r t) := by
  unfold Same
  infer_instance

private structure Visit (p : Program) (school story : InputTape) (answer : Bool) (title : State) where
  offer : State
  visit : State
  path : List Cursor
  valid : Round p school story answer title offer visit path

private def roundTrip (p : Program) (school story : InputTape) (answer : Bool) (title : State) :
    Option (Visit p school story answer title) := do
  let init ← certify (transition p title (.enter 0))
  let offer ← follow p school init.val (some prompt) false
  let reply ← certify (transition p offer.val (.answer answer))
  let saved ← follow p {} reply.val none answer
  let start ← certify (transition p saved.val (.enter 1))
  let visit ← follow p story start.val (some ceremony) false
  let path ← tour p visit.val
  return ⟨offer.val,visit.val,path.val,init.val,reply.val,saved.val,start.val,init.property,
    offer.property,reply.property,saved.property,start.property,visit.property,path.property⟩

private def contrastProof (p : Program) (cat : Catalog) (actions : List Action)
    (school story : InputTape) : Option (PLift (Contrast p cat)) := do
  let a ← certify (replay p {} actions)
  if seed : a.val.cursor = some ⟨6514,340⟩ then
    let ta ← follow p {} a.val none true
    let x ← roundTrip p school story false ta.val
    let back ← certify (replay p x.visit (List.replicate x.path.length .advance ++ [.interrupt]))
    let y ← roundTrip p school story true back.val
    if diff : Same x.offer.regs y.offer.regs ∧ Same x.visit.regs a.val.regs ∧ Same y.visit.regs y.offer.regs ∧
        present cat x.path GraduationEffect.twins.card = true ∧
        present cat y.path GraduationEffect.twins.card = false then
      return ⟨⟨a.val,ta.val,school,story,x.offer,x.visit,x.path,back.val,y.offer,y.visit,y.path,
        replay_sound a.property,seed,ta.property,x.valid,back.property,y.valid,diff⟩⟩
    else none
  else none

/-- The checkpoint pool is history-pruned. Recover the complete input tape
from the original trace, then validate the proposed contrast from scratch. -/
private def inputs (p : Program) (path : Solver.Path) : Option InputTape := do
  let n := Solver.actionCount path.moves
  let row ← (replayTraceStarts p (.ofPath path) #[n])[n]?
  let mut tape : InputTape := {}
  for (pos,a) in row.inputs.reverse do
    tape := tape.insert pos ((tape[pos]?.getD #[]).push a)
  return tape

private def witness (p : Program) (cat : Catalog) (db : Corpus) : Option (PLift (Contrast p cat)) := do
  let seed ← (db.atSite ⟨6514,340⟩).find? fun row =>
    row.state.regs.read ⟨.g,1007⟩ ≥ 2 && row.state.regs.read ⟨.f,14⟩ == 1
  let school := (← inputs p seed).insert ⟨6422,445⟩ #[.choose 1]
  let story ← inputs p (← (db.atSite ceremony)[0]?)
  contrastProof p cat (Solver.expand seed.moves) school story

def contrast (p : Program) (cat : Catalog) (db : Corpus) := (witness p cat db).isSome

theorem contrast_sound {cat db} (ok : contrast p cat db) : Contrast p cat :=
  ((witness p cat db).get ok).down

/-- G60 wins over the G57 fallback, even though it entails G57.
The two disjoint G51 answers both invite Kouko. Only the G60 branch
forces Mei and Misae together regardless of G63. -/
theorem priority {g : Nat → Int} (bits : Binary g) (image : Image g) (b : Bool) :
    let r := (schoolRoster g).invite b
    (g 60 = 1 → g 57 = 1 ∧ g 61 = 0 ∧ r.mei ∧ r.misae) ∧
    (g 61 = 1 → g 57 = 1 ∧ g 60 = 0 ∧ r.mei = false) ∧
    (g 51 = 1 → r.kouko ∧ ((g 60 = 1 ∧ r.mei ∧ r.misae) ∨
      (g 60 = 0 ∧ r.misae = (g 63 == 1)))) := by
  obtain ⟨_,_,_,_,exclusive,requires⟩ := image
  have zero : g 60 = 1 → g 61 = 0 := fun h =>
    (bits (18,61) (by decide)).resolve_right (exclusive h).1
  rcases bits (21,60) (by decide) with no | yes
  · simp [schoolRoster,Roster.invite,show g 60 = 0 from no]
    exact ⟨fun h => ⟨requires.mp (.inr h),fun _ => by omega⟩,fun h => .inl h⟩
  · simp [schoolRoster,Roster.invite,show g 60 = 1 from yes,zero yes,requires.mp (.inl yes)]
    exact fun h => .inl h

end Clannad.Verify.SchoolGraduation
