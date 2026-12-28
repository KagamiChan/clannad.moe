import Clannad.SchoolGraduation

namespace Clannad.Verify.SaveCompleteness
open Guide GlobalInvariants

private def g (i : Nat) : Slot := ⟨.g,i⟩

/-- Steam reads the shared target/event columns and the achievement catalog.
RealLive-only aliases cannot discharge a Steam obligation. -/
def bound (d : SaveData) : List Nat :=
  let b := d.bindings
  let s := b.steamState
  ([0,s.comboCurrent,s.extra,s.ending,s.finalFlag,s.schoolF23,s.schoolF610,s.schoolF831,
    s.achievementCount,s.mode,s.comboBest] ++
   b.clears.toList.map (·.flag) ++ d.achievements.toList.map (·.flag) ++
   b.targets.toList.flatMap (fun t => (t.both.getD #[]).toList) ++
   b.events.toList.flatMap (fun e => (e.both.getD #[]).toList) ++
   (SchoolArchive.fields b.school).toList).eraseDups

def outputs := [41,1004,1005,1006,1600,1601]
def presentation := [21,40]

private def guard (i n dst : Nat) :=
  Op.test (.bin .eq (.read (g i)) (.lit n)) dst

/-- Both arms rejoin without any input, transfer or other state change.
The movie can additionally latch its own bit. -/
def window (sc pc : Nat) : Option Op :=
  match sc,pc with
  | 6900,899 => some (guard 21 1 912)
  | 6900,911 => some (.go 919)
  | 6900,912 => some (guard 21 0 919)
  | 6502,481 => some (guard 40 0 485)
  | 6502,482 => some (.set (g 40) (.lit 1))
  | 6502,483 | 6502,486 => some (.event .movie)
  | 6502,484 => some (.go 487)
  | 6502,485 => some (guard 40 1 487)
  | _,_ => none

def windows (p : Program) :=
  [(6900,899,919),(6502,481,487)].all fun (sc,start,stop) =>
    (List.range' start (stop-start)).all fun pc =>
      (p.fetch ⟨sc,pc⟩).any fun i =>
        match window sc pc with
        | some op => i.op == op
        | none => match i.op with | .nar _ => true | _ => false

def reads : Op → List Slot
  | .test e _ | .set _ e => Solver.readSlots e
  | _ => []

private def covers (ids : List Nat) (s : Slot) := decide (s.bank = .g → s.index ∈ ids)

def line (ids : List Nat) (sc pc : Nat) (i : Instr) :=
  ((reads i.op).all (covers ids) || window sc pc == some i.op) &&
  i.op.destination.toList.all (covers (ids ++ outputs ++ presentation))

def titleSlots (p : Program) :=
  p.mode :: (p.entries.toList.flatMap fun e => Solver.readSlots e.guard) ++
    (p.promotions.toList.flatMap fun e => Solver.readSlots e.guard)

def inventory (p : Program) :=
  ((titleSlots p ++ (SlotTable.ofScenes p.sceneList).slots.toList).filterMap fun k =>
    if k.bank == .g then some k.index else none).eraseDups

def partition (p : Program) (d : SaveData) :=
  let ids := bound d
  let all := ids ++ outputs ++ presentation
  d.bindings.steamState == ⟨23,34,44,45,50,53,54,123,1007,1010⟩ &&
  p.mode == g 1007 && all.length == 76 && decide all.Nodup &&
  decide ((inventory p).Perm all) && windows p &&
  (titleSlots p).all (covers ids) &&
  checkProgramAt p (line ids) (fun _ _ _ => true)

variable {p : Program} {d : SaveData}

theorem partition_sound (ok : partition p d) :
    let all := bound d ++ outputs ++ presentation
    all.length = 76 ∧ all.Nodup ∧ (inventory p).Perm all ∧ windows p ∧
      ∀ k ∈ titleSlots p, k.bank = .g → k.index ∈ bound d := by
  simp only [partition,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,covers,and_assoc] at ok
  exact let ⟨_,_,size,unique,perm,blocks,title,_⟩ := ok
        ⟨size,unique,perm,blocks,title⟩

theorem access_sound {c : Cursor} {i : Instr} (ok : partition p d) (fetch : p.fetch c = some i) :
    ((∀ k ∈ reads i.op, k.bank = .g → k.index ∈ bound d) ∨ window c.scene c.pc = some i.op) ∧
    (∀ k ∈ i.op.destination.toList, k.bank = .g → k.index ∈ bound d ++ outputs ++ presentation) := by
  have pass := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2
    (by simp [line,reads,Op.destination]) fetch
  simpa only [line,covers,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] using pass

open SchoolArchive SchoolGraduation

/-- The first matching row wins. The caller validates binary inputs. -/
def answer (v : Nat → Int) (r : SchoolRecord) :=
  let a := r.answers.toList.find? fun a =>
    (a.flags.toList.any fun i => v i != 0) &&
    ((a.require.getD #[]).toList.all fun i => v i != 0) &&
    ((a.absent.getD #[]).toList.all fun i => v i == 0)
  (a.map (·.value)).orElse fun _ => r.fallback

def record (s : SchoolSave) (q : String) := s.records.find? (·.question == q)
def decode (s : SchoolSave) (v : Nat → Int) (q : String) :=
  (record s q).bind (answer v)

private def one (i : Nat) (value : String) : SchoolAnswer := {flags := #[i], value}

/-- Bind question identities independently of JSON record order. -/
def school (s : SchoolSave) :=
  let row := fun q a fallback => record s q == some ⟨q,a,fallback⟩
  s.requires == 1 && s.records.size == 10 &&
  row "nagisa_1780" #[one 56 "nagisa_1790"] "nagisa_1800" &&
  row "apr20_0210" #[one 55 "apr20_0220",one 62 "apr20_0230"] none &&
  row "apr22_0180" #[one 52 "apr22_0190"] "apr22_0200" &&
  row "nagisa_0520" #[one 58 "nagisa_0520"] none &&
  row "apr22_0310" #[one 59 "apr22_0320"] "apr22_0330" &&
  row "apr23_1100" #[one 57 "apr23_1110"] "apr23_1120" &&
  row "nagisa_0110" #[one 60 "nagisa_0120", {flags := #[61,57],value := "nagisa_0130"}] none &&
  row "nagisa_0930" #[one 63 "nagisa_0930"] none &&
  row "nagisa_1250" #[{one 51 "nagisa_1250" with absent := some #[60]}] none &&
  row "nagisa_1280" #[{one 51 "nagisa_1280" with require := some #[60]}] none

abbrev Answers := String → Option String

def Restored (a : Answers) (f : Nat → Int) :=
  a "nagisa_1780" = (if f 601 = 1 then some "nagisa_1790" else some "nagisa_1800") ∧
  a "apr20_0210" = (if f 613 = 1 then some "apr20_0220" else if f 611 = 1 then some "apr20_0230" else none) ∧
  a "apr22_0180" = (if f 31 = 1 then some "apr22_0190" else some "apr22_0200") ∧
  a "nagisa_0520" = (if f 826 = 1 then some "nagisa_0520" else none) ∧
  a "apr22_0310" = (if f 14 = 1 then some "apr22_0320" else some "apr22_0330") ∧
  a "apr23_1100" = (if f 17 = 1 then some "apr23_1110" else some "apr23_1120") ∧
  a "nagisa_0110" = (if f 21 = 1 then some "nagisa_0120" else if f 18 = 1 then some "nagisa_0130" else none) ∧
  a "nagisa_0930" = (if f 833 = 1 then some "nagisa_0930" else none) ∧
  a "nagisa_1250" = (if f 29 = 1 ∧ f 21 = 0 then some "nagisa_1250" else none) ∧
  a "nagisa_1280" = (if f 29 = 1 ∧ f 21 = 1 then some "nagisa_1280" else none)

variable {s : SchoolSave} {v f : Nat → Int}

theorem decode_sound (ok : school s) (bits : Binary v) (image : Image v)
    (copy : ∀ x ∈ pairs, f x.1 = v x.2) : Restored (decode s v) f := by
  simp only [school,Bool.and_eq_true,beq_iff_eq] at ok
  simp [pairs,Binary] at copy bits
  simp [Restored,decode,ok,copy,answer,one,List.find?_cons,Option.orElse]
  have relation := image.2.2.2.2.2
  obtain ⟨a,b,_,_,c,d,e,h,i,j,k,l,_,m⟩ := bits
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases d <;> simp [*]
  · cases c <;> cases l <;> simp [*]
  · cases b <;> simp [*]
  · cases i <;> simp [*]
  · cases h <;> simp [*]
  · cases e <;> simp [*]
  · cases j <;> cases k <;> cases e <;> simp_all
  · cases m <;> simp [*]
  · cases a <;> cases j <;> simp [*]
  · cases a <;> cases j <;> simp [*]

def attendance (a : Answers) : Roster :=
  ⟨a "apr22_0180" == some "apr22_0190" && (a "nagisa_0520").isSome,
   a "apr22_0310" == some "apr22_0320",
   a "nagisa_0110" == some "nagisa_0120",
   a "nagisa_0110" == some "nagisa_0120" || (a "nagisa_0930").isSome,
   (a "nagisa_1250").isSome || (a "nagisa_1280").isSome⟩

theorem attendance_sound {a : Answers} (decoded : Restored a f)
    (bits : Binary v) (image : Image v) (copy : ∀ x ∈ pairs, f x.1 = v x.2) :
    attendance a = schoolRoster v := by
  simp [pairs] at copy
  unfold Restored at decoded
  simp [attendance,decoded,copy,schoolRoster]
  simp [Binary,pairs] at bits
  obtain ⟨_,_,_,_,exclusive,relation⟩ := image
  repeat' apply And.intro
  all_goals (repeat' split) <;> simp_all <;> omega

/-- From a fresh session through any number of accepted or declined saves
to the ceremony, the imported answers predict the actual VM tour. -/
theorem ceremony_sound {p : Program} {cat : Catalog} {s : SchoolSave} {start : Cursor}
    {gate : Expr} {graph : Solver.Graph} {cards : List CardSite} {q : SkipBypass.Spec}
    {t : State} {m : Choices} {es : FormulaEvents} {l : Log}
    (ok : school s) (archive : SchoolArchive.check p s start gate)
    (fr : frame p) (factor : factors p graph) (roster : Graduation.check p cat)
    (run : Session p cards q t m es l) (pos : t.cursor = some ⟨6800,7369⟩) :
    let a := decode s (fun i => t.regs.read ⟨.g,i⟩)
    Restored a (fun i => t.regs.read ⟨.f,i⟩) ∧
    ∃ path, Graduation.Tour p t [] path ∧
      Matches cat path ((attendance a).invite (t.regs.read ⟨.f,615⟩ == 1)) := by
  obtain ⟨r,_,_,cs,path,_,_,_,_,bank,same,hit,bits,image,tour,matchesTour⟩ :=
    SchoolGraduation.session_sound archive fr factor roster run pos
  have copy : ∀ x ∈ pairs, t.regs.read ⟨.f,x.1⟩ = t.regs.read ⟨.g,x.2⟩ :=
    fun x hx => (same x hx).trans (bank x hx).symm
  have decoded := decode_sound (f := fun i => t.regs.read ⟨.f,i⟩) ok bits image copy
  refine ⟨decoded,path,tour,?_⟩
  rw [attendance_sound decoded bits image copy,hit]
  cases h : cs.contains ⟨7100,1350⟩ <;> rw [h] at matchesTour <;> exact matchesTour

end Clannad.Verify.SaveCompleteness
