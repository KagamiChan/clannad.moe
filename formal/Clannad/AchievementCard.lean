import Clannad.SkipCut
import Clannad.BatchReplay

namespace Clannad.Verify.AchievementCard
open GlobalInvariants

/-! A local achievement target can mark the instruction immediately before
its first-award test, or a later point dominated by that test. The latter
case must account for callers, returns, interrupts and repeated plays. -/

private def slot (b : AchBlock) : Slot := ⟨.g,b.flag⟩
private def gate (b : AchBlock) : Cursor := ⟨b.scene,b.testPc⟩
private def grant (b : AchBlock) : Cursor := ⟨b.scene,b.testPc+1⟩
private def fresh (b : AchBlock) : Expr := .bin .eq (.read (slot b)) (.lit 0)

private def block (p : Program) (b : AchBlock) :=
  isMonotoneSlot (slot b) &&
  (p.fetch (gate b)).map Instr.op == some (.test (fresh b) (b.testPc+3)) &&
  (p.fetch (grant b)).map Instr.op == some (.set (slot b) (.lit 1))

private def arms (b : AchBlock) : List CardSite :=
  [true,false].map fun v => {id := "", site := {cursor := gate b, branch := some (fresh b,v)}}

private def cut (b : AchBlock) (c : Cursor) : SkipCut.Cut :=
  ⟨[(b.scene,b.testPc+1,c.pc)],[]⟩

private def before (p : Program) (b : AchBlock) (c : Cursor) :=
  (⟨c.scene,c.pc+1⟩ : Cursor) == gate b && (p.fetch c).any fun ins =>
    match ins.op with
    | .nar .. => true
    | .set r _ => r != slot b
    | _ => false

variable {p : Program} {b : AchBlock} {s t : State} {a : Action} {c : Cursor}

private theorem forced (ok : block p b = true) (pos : s.cursor = some (grant b))
    (run : transition p s a = some t) : t.regs.read (slot b) = 1 := by
  simp only [block,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,f,op⟩ := Option.map_eq_some.mp ok.2
  cases a <;> simp [transition,pos,f,op,execute,Expr.eval] at run
  cases run
  simp [Store.read_write]

-- A repeat clear bypasses the entire award sequence. Its only writer
-- must lead immediately into this achievement test.
private def repeats (b : AchBlock) :=
  orbGainBlocks.filter fun g => g.scene == b.scene && g.testPc+2 == b.testPc

private def bypass (g : OrbGainBlock) : CardSite :=
  {id := "", site := {cursor := ⟨g.scene,g.testPc⟩, branch := some (.bin .eq (.read ⟨.g,g.flag⟩) (.lit 0),false)}}

private def guarded (p : Program) (b : AchBlock) :=
  (repeats b).all fun g =>
    let r : Slot := ⟨.g,g.flag⟩
    r != p.mode && checkProgramAt p (fun sc pc i =>
      i.op.destination != some r || (⟨sc,pc+1⟩ : Cursor) == gate b) (fun _ _ _ => true)

private def Clean (b : AchBlock) (s : State) :=
  ∀ g ∈ repeats b, s.regs.read ⟨.g,g.flag⟩ = 0

private theorem clean_step (ok : guarded p b = true) (step : transition p s a = some t)
    (away : t.cursor ≠ some (gate b)) (clean : Clean b s) : Clean b t := by
  intro g mem
  have zero := clean g mem
  obtain ⟨mode,scan⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g mem)
  have frame : (title p s).regs.read ⟨.g,g.flag⟩ = 0 := by simp [title,titleUpdate_read_ne (bne_iff_ne.mp mode),Store.read_persistent,zero]
  cases cur : s.cursor with
  | none =>
    cases a <;> simp [transition,cur,enterTitle] at step
    rename_i i
    cases f : p.entries[i]? <;> simp [f,guard] at step
    split at step <;> cases step
    exact (Store.read_persistent s.regs g.flag).trans zero
  | some c =>
    cases f : p.fetch c <;> simp only [transition,cur,f,Option.bind_eq_bind,Option.some_bind,Option.none_bind] at step
    · contradiction
    have wr := checkProgramAt_sound scan (fun _ _ _ _ _ _ _ _ _ => rfl) f
    revert wr away
    apply execute_cases (motive := fun op _ v => v.cursor ≠ some (gate b) →
      (op.destination != some (⟨.g,g.flag⟩ : Slot) || (⟨c.scene,c.pc+1⟩ : Cursor) == gate b) = true →
      v.regs.read ⟨.g,g.flag⟩ = 0) step
    all_goals intros <;> try first | exact frame | exact zero | split <;> first | exact zero | exact frame
    all_goals rename_i away wr
    all_goals simp [Op.destination,Store.read_write,zero] at away wr ⊢
    all_goals exact fun eq => False.elim (away (wr.resolve_left (fun h => h eq.symm)))

private def entrances (b : AchBlock) := arms b ++ (repeats b).map bypass

private def after (p : Program) (b : AchBlock) (c : Cursor) :=
  c.pc ≥ b.testPc+5 && guarded p b &&
    SkipCut.check p (cut b c) (entrances b) {id := "",site := {cursor := c}}

/-- A run ending without the bit cannot have crossed either test edge.
The one-instruction delay between the test and write matters here. -/
private theorem missing {names : NameMode} (mono : checkMonotone p = true)
    (ok : block p b = true) (writers : guarded p b = true) (run : Reachable p s t)
    (off : t.regs.read (slot b) ≠ 1) (out : t.cursor ≠ some (grant b))
    (endPos : t.cursor ≠ some (gate b)) (start : Reachable p {names} s) :
    (Clean b s → SkipCut.Avoid p (entrances b) s t) ∧ s.cursor ≠ some (grant b) ∧ s.cursor ≠ some (gate b) := by
  induction run with
  | refl => exact ⟨fun _ => .refl _,out,endPos⟩
  | @cons s u t step rest ih =>
    have bit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨tail,no,away⟩ := ih off out endPos (start.trans (.cons step (.refl _)))
    have zero := ((checkMonotone_sound mono).2 names start _ bit).resolve_right (fun h => off ((checkMonotone_sound mono).1 (.cons step rest) _ bit h))
    obtain ⟨a,move⟩ := step
    have absent : s.cursor ≠ some (gate b) := by
      intro pos
      simp only [block,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨_,f,op⟩ := Option.map_eq_some.mp ok.1.2
      cases a <;> simp [transition,pos,f,op,execute,fresh,Expr.eval,zero,truth] at move
      cases move
      exact no rfl
    refine ⟨?_,fun pos => off ((checkMonotone_sound mono).1 rest _ bit (forced ok pos move)),absent⟩
    intro clean
    refine .cons move ⟨{},?_⟩ (tail (clean_step writers move away clean))
    intro z member
    rcases List.mem_append.mp member with h | h
    · simp [arms] at h
      rcases h with rfl | rfl <;> simp [CardSite.matches,Observation.matches,absent]
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp h
    simp [bypass,CardSite.matches,Observation.matches,Expr.eval,clean g mem,truth]

private theorem after_sound {names : NameMode} (mono : checkMonotone p = true)
    (ok : block p b = true) (pass : after p b c = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some c) :
    s.regs.read (slot b) = 1 := by
  simp only [after,Bool.and_eq_true,decide_eq_true_eq] at pass
  apply Classical.byContradiction
  intro off
  have out : s.cursor ≠ some (grant b) := fun eq => by
    have h := congrArg Cursor.pc (Option.some.inj (pos.symm.trans eq))
    change c.pc = b.testPc+1 at h
    omega
  have away : s.cursor ≠ some (gate b) := fun eq => by
    have h := congrArg Cursor.pc (Option.some.inj (pos.symm.trans eq))
    change c.pc = b.testPc at h
    omega
  have path := (missing mono ok pass.1.2 reach off out away (.refl _)).1 (fun _ _ => rfl)
  have no := SkipCut.check_sound pass.2 rfl path .advance {}
  simp [CardSite.matches,Observation.matches,pos,allowsHistory] at no

private theorem firstAward (ok : block p b = true) (pos : s.cursor = some (gate b))
    (zero : s.regs.read (slot b) = 0) :
    ∃ t, replay p s [.advance,.advance] = some t ∧ t.regs.read (slot b) = 1 := by
  simp only [block,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,f,op⟩ := Option.map_eq_some.mp ok.1.2
  obtain ⟨_,g,set⟩ := Option.map_eq_some.mp ok.2
  unfold gate at f pos; unfold grant at g
  simp [replay,transition,pos,f,op,execute,fresh,Expr.eval,truth,zero,g,set,Store.read_write,gate]

private theorem before_sound (pass : before p b c = true) (pos : s.cursor = some c) :
    ∃ t, transition p s .advance = some t ∧ t.cursor = some (gate b) ∧
      t.regs.read (slot b) = s.regs.read (slot b) := by
  simp only [before,Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨next,ins⟩ := pass
  cases f : p.fetch c <;> simp [f] at ins
  rename_i i
  cases op : i.op <;> simp [op] at ins
  all_goals simp [transition,pos,f,op,execute,next,Store.read_write]
  exact fun eq => False.elim (ins eq.symm)

/-- The combo is awarded in a helper scene, and Jet Saitou is an option
with intervening choices. Neither has a local automatic card binding. -/
def required (flag : Nat) :=
  (103 ≤ flag && flag ≤ 113) || (116 ≤ flag && flag ≤ 117) ||
  flag == 119 || flag == 120 || flag == 122

def check (p : Program) (cards : Array CardSite) (flag : Nat) :=
  achBlocks.any fun b => b.flag == flag && block p b && !cards.isEmpty && cards.toList.all fun z =>
    before p b z.site.cursor || after p b z.site.cursor

/-- Every physical binding of the declared target guarantees ownership.
On a first visit to a pre-award card three automatic steps suffice.
Later cards require ownership already, even across interrupted runs.
Replay independently witnesses the selected route and its history. -/
theorem check_sound {cards : Array CardSite} {flag : Nat} (mono : checkMonotone p = true)
    (ok : check p cards flag = true) :
    ∀ z ∈ cards, ∀ {names : NameMode} {u : State}, Reachable p {names} u →
      u.cursor = some z.site.cursor →
      u.regs.read ⟨.g,flag⟩ = 1 ∨
        ∃ v, replay p u [.advance,.advance,.advance] = some v ∧ v.regs.read ⟨.g,flag⟩ = 1 := by
  simp only [check,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Array.mem_toList] at ok
  obtain ⟨b,_,⟨⟨rfl,valid⟩,_⟩,all⟩ := ok
  intro z mem names u reach pos
  have link := all z mem
  rcases link with pre | post
  · have bit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    rcases (checkMonotone_sound mono).2 names reach _ bit with zero | one
    · obtain ⟨t,step,cur,eq⟩ := before_sound pre pos
      obtain ⟨v,run,result⟩ := firstAward valid cur (eq.trans zero)
      exact .inr ⟨v,by simpa only [replay,step,Option.bind_some,Option.some_bind] using run,result⟩
    · exact .inl one
  · exact .inl (after_sound mono valid post reach pos)

end Clannad.Verify.AchievementCard
