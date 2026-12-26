import Clannad.SaveProgress
import Clannad.Persistent

namespace Clannad.Verify.SaveMeta
open GlobalInvariants Guide

private def g (i : Nat) : Slot := ⟨.g,i⟩
private def mode := g 1007
private def first (e : Expr) := Expr.bin .and (.bin .lt (.read mode) (.lit 1)) e

/-- Promotion two is evaluated after the mode-one update. The third rule
may immediately advance to three. Entry indices are zero based. -/
def unlock (p : Program) (flags : List Nat) :=
  decide (flags.Perm schoolClearFlags) && p.mode == mode &&
  (match p.promotions.toList with
   | [a,b,c] =>
     (match a.guard with
      | .bin .and _ e => a.guard == first e
      | _ => false) && a.mode == 1 && b.mode == 2 && b.guard == promo2Guard &&
        c.mode == 3 && c.guard == promo3Guard
   | _ => false) &&
  p.entries[1]?.any (fun e => e.scene == 6800 && e.guard == .bin .ge (.read mode) (.lit 2))

def Cleared (flags : List Nat) (r : Store) := ∀ i ∈ flags, r.read (g i) = 1

variable {p : Program} {s t : State} {flags : List Nat} {names : NameMode}

private theorem guard_iff (perm : flags.Perm schoolClearFlags) (r : Store) :
    (promo2Guard.eval r != 0) = true ↔ r.read mode < 2 ∧ Cleared flags r := by
  have same : Cleared flags r ↔ Cleared schoolClearFlags r :=
    ⟨fun h i m => h i (perm.symm.subset m),fun h i m => h i (perm.subset m)⟩
  rw [same]
  simp [Cleared,schoolClearFlags,mode,g,promo2Guard,Expr.eval,truth,and_assoc]

private theorem updated (ok : unlock p flags = true) (r : Store) :
    2 ≤ (titleUpdate p r).read mode ↔ 2 ≤ r.read mode ∨ Cleared flags r := by
  simp only [unlock,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at ok
  obtain ⟨perm,slot,rules,_⟩ := ok
  split at rules <;> try contradiction
  rename_i a b c ps
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at rules
  obtain ⟨one,m1,m2,second,m3,third⟩ := rules
  split at one <;> try contradiction
  rename_i _ e shape
  have eq := eq_of_beq one
  unfold titleUpdate
  rw [← Array.foldl_toList,ps]
  have last (u : Store) :
      2 ≤ (if promo3Guard.eval u != 0 then u.write mode 3 else u).read mode ↔ 2 ≤ u.read mode := by
    split
    · rename_i h
      simp [promo3Guard,Expr.eval,truth] at h
      simp [Store.read_write,mode,g,h.1]
    · rfl
  have mid (u : Store) :
      2 ≤ (if promo2Guard.eval u != 0 then u.write mode 2 else u).read mode ↔
        2 ≤ u.read mode ∨ Cleared flags u := by
    by_cases clear : Cleared flags u <;> split <;> rename_i h <;>
      simp [guard_iff perm,clear,Store.read_write] at h ⊢ <;> omega
  simp only [List.foldl_cons,List.foldl_nil,slot,m1,m2,m3,second,third,last,mid]
  split
  · rename_i h
    rw [eq] at h
    simp [first,Expr.eval,truth] at h
    have keep : Cleared flags (r.write mode 1) ↔ Cleared flags r := by
      have away : ∀ i ∈ flags, g i ≠ mode := fun i hi =>
        (show ∀ i ∈ schoolClearFlags, g i ≠ mode by decide) i (perm.subset hi)
      simp +contextual [Cleared,Store.read_write,away]
    rw [keep,Store.read_write]
    simp
    omega
  · rfl

theorem promotion_sound (ok : unlock p flags = true) (r : Store) :
    ∃ b, p.promotions[1]? = some b ∧ b.mode = 2 ∧
      ((b.guard.eval r != 0) = true ↔ r.read mode < 2 ∧ Cleared flags r) := by
  simp only [unlock,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at ok
  obtain ⟨perm,_,rules,_⟩ := ok
  split at rules <;> try contradiction
  rename_i a b c ps
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at rules
  exact ⟨b,by rw [← Array.getElem?_toList,ps]; rfl,rules.2.2.1,
    by rw [rules.2.2.2.1]; exact guard_iff perm r⟩

theorem unlock_sound (ok : unlock p flags = true) (s : State) :
    (transition p (title p s) (.enter 1)).isSome = true ↔
      2 ≤ s.regs.read mode ∨ Cleared flags s.regs := by
  have entry := (Bool.and_eq_true_iff.mp ok).2
  cases f : p.entries[1]? <;> simp [f] at entry
  have test : ∀ t : State, t.cursor = none →
      ((transition p t (.enter 1)).isSome = true ↔ 2 ≤ t.regs.read mode) := by
    intro t idle
    simp [transition,idle,enterTitle,f,entry.2,Expr.eval,truth,guard]
    split <;> simp_all
  rw [test _ rfl]
  simp only [title,updated ok]
  simp [Cleared,mode,g,Store.read_persistent]

private def has (p : Program) (c : Cursor) (op : Op) :=
  (p.fetch c).map Instr.op == some op

private def next (c : Cursor) : Cursor := {c with pc := c.pc + 1}

variable {c : Cursor} {f : Nat} {sites : Array Cursor}

/-- The write index is untrusted. Check both directions, including
non-assignment destinations and implicit writes by title promotions. -/
def writers (p : Program) (f : Nat) (sites : Array Cursor) :=
  p.mode != g f && sites.all (fun pos => has p pos (.set (g f) (.lit 1))) &&
  checkProgramAt p (fun sc pc i => i.op.destination != some (g f) || sites.contains ⟨sc,pc⟩)
    (fun _ _ _ => true)

theorem writers_sound (ok : writers p f sites = true) {i : Instr}
    (fetch : p.fetch c = some i) : i.op.destination = some (g f) ↔ c ∈ sites := by
  simp only [writers,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  constructor
  · have h := checkProgramAt_sound ok.2 (fun _ _ _ _ _ _ _ _ _ => rfl) fetch
    intro dest
    simpa [dest] using h
  · intro mem
    have h := ok.1.2 c mem
    simp [has,fetch] at h
    rw [h]; rfl

theorem write_sound (ok : writers p f sites = true) (mem : c ∈ sites)
    (pos : s.cursor = some c) :
    transition p s .advance = some {s with cursor := some (next c),regs := s.regs.write (g f) 1} := by
  have h := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 c mem
  obtain ⟨i,fetch,op⟩ := Option.map_eq_some.mp (eq_of_beq h)
  simp [transition,pos,fetch,op,execute,Expr.eval,next]

theorem absent_sound (ok : writers p f #[] = true) (step : Step p s t) :
    t.regs.read (g f) = s.regs.read (g f) := by
  have modeNe : g f ≠ p.mode := Ne.symm (by simpa using (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1)
  have idle : (title p s).regs.read (g f) = s.regs.read (g f) := by
    simp only [title,titleUpdate_read_ne modeNe]
    exact Store.read_persistent _ _
  obtain ⟨a,run⟩ := step
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at run
    rename_i i
    cases h : p.entries[i]? <;> simp [h,guard] at run
    split at run <;> cases run
    exact Store.read_persistent _ _
  | some pc =>
    cases fetch : p.fetch pc <;> simp [transition,pos,fetch] at run
    rename_i i
    have safe : i.op.destination ≠ some (g f) := by simp [writers_sound ok fetch]
    revert safe
    apply execute_cases (motive := fun op _ u => op.destination ≠ some (g f) →
      u.regs.read (g f) = s.regs.read (g f)) run <;> intros
    all_goals try first | rfl | exact idle | split <;> first | rfl | exact idle
    all_goals rename_i h; simp [Op.destination] at h; simp [Store.read_write,Ne.symm h]

/-- Reuse the conservation checker's inventory. The grant and debit
instructions are checked separately from the reachability invariant. -/
def sitesForFlag (f : Nat) : Array Cursor :=
  if f == 32 then orbSpendBlocks.toArray.map fun b => ⟨b.scene,b.testPc+1⟩
  else (orbGainBlocks.filter (·.flag == f)).toArray.map fun b => ⟨b.scene,b.testPc+1⟩

private def change (f : Nat) :=
  Expr.bin (if f == 32 then .sub else .add) (.read (g 0)) (.lit 1)

def wish (p : Program) (rows : Array SaveClear) :=
  SaveProgress.checkOrbs p rows && [32,10,33].all fun f =>
    let cs := sitesForFlag f
    writers p f cs && cs.all fun pos => has p (next pos) (.set (g 0) (change f))

theorem wish_sound {rows : Array SaveClear} (ok : wish p rows = true)
    (flag : f ∈ [32,10,33]) (site : c ∈ sitesForFlag f)
    (reach : Reachable p {names} s) (pos : s.cursor = some c) :
    s.regs.read (g f) = 0 ∧
    (if f = 32 then s.regs.read (g 2) = 1 ∧ 0 < s.regs.read (g 0)
     else s.regs.read (g 32) = 1) ∧
    ∃ u v, transition p s .advance = some u ∧ transition p u .advance = some v ∧
      v.regs.read (g f) = 1 ∧
      v.regs.read (g 0) = s.regs.read (g 0) + (if f = 32 then -1 else 1) := by
  simp only [wish,Bool.and_eq_true,List.all_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  have vm := (Bool.and_eq_true_iff.mp ok.1).2
  have inv := checkLightOrbs_sound vm names reach
  have writes := (ok.2 f flag).1
  have set := write_sound writes site pos
  obtain ⟨i,fetch,op⟩ := Option.map_eq_some.mp (eq_of_beq ((ok.2 f flag).2 c site))
  have adjust := show ∃ u v, transition p s .advance = some u ∧ transition p u .advance = some v ∧
      v.regs.read (g f) = 1 ∧
      v.regs.read (g 0) = s.regs.read (g 0) + (if f = 32 then -1 else 1) from by
    rw [set]
    have nz : f ≠ 0 := by simp at flag; omega
    by_cases h : f = 32 <;> simp [transition,fetch,op,execute,change,g,h,Expr.eval,Store.read_write,nz,Ne.symm nz] <;> omega
  refine ⟨?_,?_,adjust⟩
  · rcases List.mem_cons.mp flag with rfl | gain
    · simp [sitesForFlag] at site
      obtain ⟨b,mem,rfl⟩ := site
      exact inv.atSpendSet b mem pos
    · simp [sitesForFlag,show f ≠ 32 by simp at gain; omega] at site
      obtain ⟨b,⟨mem,rfl⟩,rfl⟩ := site
      exact inv.atGainSet b mem pos
  · split
    · subst f
      simp [sitesForFlag,orbSpendBlocks] at site
      rcases site with rfl | rfl <;>
        exact ⟨inv.inSpendFukoOk _ pos (by decide),inv.inSpendPosOk _ pos (by decide)⟩
    · rename_i other
      have after := checkLightOrbs_sound vm names (reachableTrans reach (.cons (.act _ set) (.refl _)))
      simp at flag
      rcases flag with rfl | rfl | rfl
      · contradiction
      · simpa [Store.read_write,g] using after.wish10ReqSpend (by simp [Store.read_write,g])
      · simpa [Store.read_write,g] using after.wish33ReqSpend (by simp [Store.read_write,g])

private def repeatAt (pc : Nat) : Cursor := ⟨6803,pc⟩

/-- The write-only point belongs to the same ending as every later
display site. A repeated play may leave this scene at the menu. -/
def repeatPlay (p : Program) (f : Nat) (cards : Array CardSite) (points : Array Observation) :=
  f == 43 && checkEndings p && writers p f #[repeatAt 87] &&
  decide (points = #[{cursor := repeatAt 87,action := some .advance}]) &&
  !cards.isEmpty && cards.all (fun z =>
    inTrueEndPostClear z.site.cursor.scene z.site.cursor.pc && (p.fetch z.site.cursor).isSome) &&
  has p (repeatAt 25) (.test (.bin .eq (.read (g f)) (.lit 1)) 32) &&
  (p.fetch (repeatAt 26)).any fun i => match i.op with
    | .menu k os => k == ⟨.f,1089⟩ && os.size == 2
    | _ => false

variable {cards : Array CardSite} {points : Array Observation}

theorem repeat_sound (ok : repeatPlay p f cards points = true)
    (pos : s.cursor = some ⟨6803,25⟩) :
    transition p s .advance =
      some {s with cursor := some ⟨6803,if s.regs.read (g f) = 1 then 26 else 32⟩} ∧
    (∀ i, (transition p {s with cursor := some ⟨6803,26⟩} (.choose i)).isSome = true ↔ i < 2) := by
  simp only [repeatPlay,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,test,menu⟩ := ok
  obtain ⟨i,fetch,op⟩ := Option.map_eq_some.mp (eq_of_beq test)
  constructor
  · by_cases h : s.regs.read (g f) = 1 <;>
      simp [transition,pos,← show repeatAt 25 = ⟨6803,25⟩ from rfl,fetch,op,execute,Expr.eval,truth,h] <;> simp [repeatAt]
  · cases h : p.fetch (repeatAt 26) <;> simp [h] at menu
    rename_i j
    cases o : j.op <;> simp [o] at menu
    intro k
    change (transition p {s with cursor := some (repeatAt 26)} (.choose k)).isSome = true ↔ _
    by_cases lt : k < 2 <;> simp [transition,h,o,execute,guard,menu.2,lt]

theorem ending_sound (ok : repeatPlay p f cards points = true) :
    (∀ o ∈ points, ∀ u : State, u.cursor = some o.cursor →
      ∃ v, transition p u .advance = some v ∧ v.regs.read (g f) = 1) ∧
    (∀ z ∈ cards, ∀ {names : NameMode} {u : State}, Reachable p {names} u →
      u.cursor = some z.site.cursor → u.regs.read (g f) = 1) := by
  simp only [repeatPlay,Bool.and_eq_true,and_assoc,decide_eq_true_eq,beq_iff_eq,Array.all_eq_true_iff_forall_mem] at ok
  obtain ⟨rfl,vm,write,rfl,_,post,_⟩ := ok
  constructor
  · intro o mem u pos
    simp at mem
    subst o
    exact ⟨_,write_sound write (by simp) pos,by simp [Store.read_write]⟩
  · intro z mem names u reach pos
    exact (checkEndings_sound vm names reach).inPostClear6803Ok _ pos (post z mem).1

def target (p : Program) (f : Nat) (sites : Array Cursor) (cards : Array CardSite) :=
  !sites.isEmpty && writers p f sites && sites.all fun pos => cards.toList.any (·.site.cursor == pos)

theorem target_sound (ok : target p f sites cards = true) (mem : c ∈ sites)
    (pos : s.cursor = some c) :
    (∃ z ∈ cards, z.site.cursor = c) ∧
    ∃ t, transition p s .advance = some t ∧ t.regs.read (g f) = 1 := by
  simp only [target,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,List.any_eq_true,Array.mem_toList,
    beq_iff_eq] at ok
  exact ⟨ok.2 c mem,_,write_sound ok.1.2 mem pos,by simp [Store.read_write]⟩

set_option maxHeartbeats 2000000 in
theorem generated_absent :
    writers Generated.program 16 #[] = true ∧ writers Generated.program 17 #[] = true := by
  decide +kernel

end Clannad.Verify.SaveMeta
