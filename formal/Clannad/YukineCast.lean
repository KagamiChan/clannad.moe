import Clannad.Verify.GuidanceDispatch
import Clannad.GlobalInvariants

namespace Clannad.YukineCast
open Verify.GuidanceDispatch

/-- Each leaf ends at the next question, a retry, or the scene's join.
Record encounters in order, independently of the menu nominations. -/
structure Outcome where
  dst : Cursor
  encounters : List Cursor := []
  result : Option (Nat × Int) := none
  pending : List Cursor := []

inductive Priority where
  | stop (out : Outcome)
  | bit (key : Nat) (yes no : Priority)

def Priority.predict (r : Store) : Priority → Outcome
  | .stop out => out
  | .bit k y n => if r.read ⟨.f,k⟩ = 1 then y.predict r else n.predict r

/-- Short circuiting keeps lower-ranked eligibility and unrelated flags free. -/
def ranked (rows : List (Nat × Priority)) (fallback : Priority) :=
  rows.foldr (fun (k,y) rest => .bit k y rest) fallback

private def spell (pc : Nat) := Cursor.mk 5423 pc
private def room (pc : Nat) := Cursor.mk 5424 pc
private def fake (pc : Nat) := Cursor.mk 7400 pc
private def back := Cursor.mk 423 258

/-- Unique setting sites in a single play. In particular F214 records
the second answer, and F507–509 record encounters, never nominations. -/
def sources : List (Nat × Cursor) :=
  [(2,⟨415,789⟩),(8,⟨6416,436⟩),(10,⟨6421,97⟩),(128,⟨1418,236⟩),
   (208,⟨2417,435⟩),(209,⟨2418,406⟩),(214,⟨2422,192⟩),(218,⟨2424,395⟩),
   (306,⟨3423,282⟩),(504,⟨5421,216⟩),(505,⟨5422,66⟩),
   (507,spell 247),(508,spell 338),(509,spell 208),(632,⟨418,291⟩)]

def marks := sources.map Prod.snd ++
  [spell 149,spell 158,spell 267,
   room 62,room 148,room 324,room 460,room 490,room 668,room 735,room 844,
   fake 119,fake 214,fake 353,fake 455,fake 571]

private def emit (c : Cursor) (acc : List Cursor) :=
  if marks.contains c then c :: acc else acc

private def watched (k : Slot) :=
  k.bank == .f && (k.index == 307 || sources.any (·.1 == k.index))

/-- An uninterrupted automatic segment. The base stack is arbitrary.
Its exact encounter trace excludes every competing outcome. -/
inductive Segment (p : Program) (base : List Cursor) (out : Outcome) :
    List Cursor → State → Prop where
  | done {s acc} : s.cursor = some out.dst → s.stack = out.pending ++ base → acc.reverse = out.encounters →
      (∀ k v, out.result = some (k,v) → s.regs.read ⟨.f,k⟩ = v) → Segment p base out acc s
  | step {s t c acc} : s.cursor = some c → c ≠ out.dst → transition p s .advance = some t →
      Segment p base out (emit c acc) t → Segment p base out acc s

private def walk (p : Program) (out : Outcome) : Nat → List Cursor → Cursor → List Cursor → Store → Bool
  | 0, _, _, _, _ => false
  | n+1, acc, c, ks, r =>
    if c == out.dst then
      ks == out.pending && acc.reverse == out.encounters &&
        out.result.all fun (k,v) => r.lookup ⟨.f,k⟩ == some v
    else (p.fetch c).any fun i => follow (walk p out n (emit c acc)) c ks r i.op

private theorem walk_sound {p : Program} {out : Outcome} {n : Nat} {acc ks base : List Cursor}
    {c : Cursor} {r : Store} {s : State} (ok : walk p out n acc c ks r)
    (pos : s.cursor = some c) (stack : s.stack = ks ++ base) (h : Knows r s.regs) :
    Segment p base out acc s := by
  induction n generalizing s c ks r acc with
  | zero => contradiction
  | succ n ih =>
    simp only [walk] at ok
    split at ok <;> simp_all only [Bool.and_eq_true,beq_iff_eq]
    · exact .done pos stack ok.1.2 (fun k v eq => h _ _ (by simpa [eq] using ok.2))
    cases f : p.fetch c <;> simp [f] at ok
    obtain ⟨t,step,_,_,_,pass,cur,stk,reg⟩ := follow_sound f ok pos stack h
    exact .step pos ‹c ≠ out.dst› step (ih pass cur stk reg)

structure Rule where
  src : Cursor
  plan : Priority
  pick : Option Nat := none
  stack : List Cursor := []

private def start (p : Program) (q : Rule) (r : Store) (out : Outcome) :=
  match q.pick with
  | none => walk p out 600 [] q.src q.stack r
  | some i => match (p.fetch q.src).map Instr.op with
    | some (.menu k opts) => opts.size == 2 && i < opts.size &&
        walk p out 600 [] ⟨q.src.scene,q.src.pc+1⟩ q.stack (put r k (some i))
    | _ => false

private def certify (p : Program) (q : Rule) (r : Store) : Priority → Bool
  | .stop out => start p q r out
  | .bit k y n => watched ⟨.f,k⟩ &&
      certify p q ((⟨.f,k⟩,1)::r) y && certify p q ((⟨.f,k⟩,0)::r) n

private theorem cover {p : Program} {q : Rule} {r regs : Store} {tree : Priority}
    (ok : certify p q r tree) (bits : FlagBits.Bits watched regs) (h : Knows r regs) :
    ∃ v, Knows v regs ∧ start p q v (tree.predict regs) := by
  induction tree generalizing r with
  | stop _ => exact ⟨_,h,ok⟩
  | bit k y n iy ineg =>
    simp only [certify,Bool.and_eq_true] at ok
    have extend (v : Int) (eq : regs.read ⟨.f,k⟩ = v) : Knows ((⟨.f,k⟩,v)::r) regs := by
      intro j w hw
      by_cases e : j = (⟨.f,k⟩ : Slot) <;> simp [List.lookup_cons,e,beq_false_of_ne] at hw ⊢
      all_goals first | exact h _ _ hw | exact eq.trans hw
    rcases bits _ ok.1.1 with b | b <;> simp [Priority.predict,b]
    · exact ineg ok.2 (extend _ b)
    · exact iy ok.1.2 (extend _ b)

def check (p : Program) (rules : List Rule) :=
  FlagBits.audit watched p && rules.all fun q => certify p q [] q.plan

/-- Every reachable store at the indicated question or automatic gate,
including arbitrary omitted flags and any previous number of retries. -/
theorem check_sound {p : Program} {rules : List Rule} {q : Rule} {s : State}
    {base : List Cursor} {names : NameMode} (ok : check p rules) (mem : q ∈ rules)
    (reach : Reachable p {names} s) (pos : s.cursor = some q.src) (stack : s.stack = q.stack ++ base) :
    ∃ t, (match q.pick with
      | none => s = t
      | some i => transition p s (.choose i) = some t) ∧
      Segment p base (q.plan.predict s.regs) [] t := by
  obtain ⟨audit,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,h,pass⟩ := cover (List.all_eq_true.mp all q mem)
    (FlagBits.binary audit reach) (by simp [Knows])
  cases pick : q.pick <;> simp only [start,pick] at pass
  · exact ⟨_,rfl,walk_sound pass pos stack h⟩
  cases f : p.fetch q.src <;> simp [f] at pass
  rename_i i ins
  cases op : ins.op <;> simp [op] at pass
  rename_i k opts
  exact ⟨{s with cursor := some ⟨q.src.scene,q.src.pc+1⟩, regs := s.regs.write k i},
    by simp [transition,pos,f,op,execute,guard,pass.1.2],
    walk_sound pass.2 rfl stack (put_sound h k (by simp))⟩

open Priority

private def toSite (c : Cursor) (xs : List Cursor := []) (result : Option (Nat × Int) := none) :=
  Priority.stop ⟨c,xs,result,[]⟩

private def menu (c : Cursor) (yes no : Priority) (stack : List Cursor := []) : List Rule :=
  [⟨c,yes,some 0,stack⟩,⟨c,no,some 1,stack⟩]

/-- Fuko is an independent prelude. A skipped April 22 question leaves
F214 clear. Misae wins over the twins but sets no recovery bit. -/
private def winner (pre : List Cursor) :=
  let met := fun pc => toSite back (pre ++ [spell pc])
  let saved := fun pc k => toSite back (pre ++ [spell pc]) (some (k,1))
  let rest := ranked [(2,saved 247 507),(632,met 267)] (saved 338 508)
  bit 209 (bit 214 rest (saved 208 509)) rest

def spellPlan := bit 128 (winner [spell 149,spell 158]) (winner [spell 149])

def spellRules : List Rule :=
  let offered := stop {dst := spell 130,pending := [back]}
  menu ⟨415,696⟩ (toSite ⟨415,818⟩ [⟨415,789⟩] (some (2,1))) (toSite ⟨415,818⟩) ++
  menu ⟨1418,136⟩ (toSite ⟨1418,140⟩) (toSite ⟨1418,237⟩ [⟨1418,236⟩] (some (128,1))) ++
  menu ⟨418,262⟩ (toSite ⟨418,298⟩ [⟨418,291⟩] (some (632,1))) (toSite ⟨418,298⟩) ++
  menu ⟨2418,245⟩ (toSite ⟨2418,407⟩ [⟨2418,406⟩] (some (209,1))) (toSite ⟨2418,271⟩) ++
  menu ⟨2422,113⟩ (toSite ⟨2422,146⟩) (toSite ⟨2422,193⟩ [⟨2422,192⟩] (some (214,1))) ++
  menu ⟨6421,49⟩ (toSite ⟨6421,98⟩ [⟨6421,97⟩] (some (10,1))) (toSite ⟨6421,99⟩) ++
  [{src := ⟨423,256⟩, plan := bit 504 (bit 505 (toSite back) offered) (toSite ⟨423,262⟩)}] ++
  menu (spell 130) spellPlan (toSite back) [back]

/-- Refusal consumes one question. An unavailable nomination consumes no
input. Accepting Fuko or an unmatched nomination ends at Sunohara B. -/
def storageRules : List Rule :=
  let ask := fun pc => toSite (room pc)
  let meet := fun pc => toSite (room 969) [room pc]
  let backup := meet 490
  let tomoyo := ranked [(209,ask 492)] (ask 669)
  let fuko := ranked [(128,ask 464)] tomoyo
  let nagisa := ranked [(2,ask 170)] fuko
  let twins := bit 508 (bit 306 (meet 735) (meet 844)) backup
  menu ⟨3423,110⟩ (toSite ⟨3423,153⟩) (toSite ⟨3423,283⟩ [⟨3423,282⟩] (some (306,1))) ++
  [{src := ⟨424,377⟩,plan := ask 51}] ++
  menu (room 51) (toSite (room 99) [room 62]) (ask 969) ++
  menu (room 99) nagisa (meet 148) ++
  menu (room 170) (ranked [(507,meet 324),(8,meet 324)] (meet 460)) fuko ++
  menu (room 464) backup tomoyo ++
  menu (room 492) (bit 509 (meet 668) backup) (ask 669) ++
  menu (room 669) twins backup

/-- With no initial candidate Tomoya is offered directly. Once an offer
was possible, exhausting the list without Fuko instead forces a retry.
Ryou's rejection and both Tomoya answers also restart the outer menu. -/
def girlfriendRules : List Rule :=
  let ask := fun pc => toSite (fake pc)
  let meet := fun pc v => toSite (fake 616) [fake pc] (some (620,v))
  let retry := ask 57
  let tomoyo := fun tail => bit 208 (bit 218 tail (ask 359)) tail
  let fuko := bit 128 (ask 461) retry
  let rest := tomoyo fuko
  let recover := bit 10 (bit 507 (ask 227) rest) (ask 227)
  let others := bit 2 recover (tomoyo (bit 128 (ask 461) (ask 576)))
  menu ⟨424,339⟩ (toSite ⟨424,359⟩) retry ++
  menu (fake 57) (ask 61) others ++
  menu (fake 61) (meet 119 0) (bit 307 retry (meet 214 1)) ++
  menu (fake 227) (meet 353 2) rest ++
  menu (fake 359) (meet 455 4) fuko ++
  menu (fake 461) (meet 571 3) (ask 576) ++
  menu (fake 576) retry retry

open GlobalInvariants

def writers (p : Program) := sources.all fun (k,w) =>
  (p.fetch w).map Instr.op == some (.set ⟨.f,k⟩ (.lit 1)) &&
  checkProgramAt p (fun sc pc i => i.op.destination != some ⟨.f,k⟩ || Cursor.mk sc pc == w)
    (fun _ _ _ => true)

/-- A single uninterrupted run, recording each executed instruction.
Any legal menu answer and any number of retries are permitted. -/
inductive Path (p : Program) (s : State) : List Cursor → State → Prop where
  | nil : Path p s [] s
  | more {xs u t c a} : Path p s xs u → u.cursor = some c →
      transition p u a = some t → t.cursor.isSome → Path p s (c::xs) t

theorem frame {p : Program} {k : Nat} {w : Cursor} {s t : State} {xs : List Cursor}
    (ok : writers p) (site : (k,w) ∈ sources) (run : Path p s xs t) :
    t.regs.read ⟨.f,k⟩ = if w ∈ xs then 1 else s.regs.read ⟨.f,k⟩ := by
  obtain ⟨write,scan⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (k,w) site)
  induction run with
  | nil => simp
  | @more xs u t c a _ pos step stay ih =>
    cases f : p.fetch c <;> simp [transition,pos,f] at step
    by_cases eq : w = c
    · simp [eq,f] at write
      cases a <;> simp [write,execute] at step <;> cases step <;> simp [eq,Store.read_write,Expr.eval]
    have law := checkProgramAt_sound scan (by intros; rfl) f
    simp [Ne.symm eq] at law
    simp [eq,← ih]
    revert stay law
    apply execute_cases (motive := fun op _ v => v.cursor.isSome →
      op.destination ≠ some ⟨.f,k⟩ → v.regs.read ⟨.f,k⟩ = u.regs.read ⟨.f,k⟩) step <;>
      intros
    all_goals try first | rfl | contradiction | split <;> rfl
    all_goals rename_i live ne
    all_goals simp [Op.destination] at ne
    all_goals first | simp [Store.read_write,Ne.symm ne] | split at live <;> simp_all [title]

/-- Folded priority selects the first eligible row, including ties. -/
theorem ranked_predict (r : Store) (rows : List (Nat × Priority)) (fallback : Priority) :
    (ranked rows fallback).predict r =
      (((rows.find? fun row => r.read ⟨.f,row.1⟩ == 1).map Prod.snd).getD fallback).predict r := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [ranked,List.foldr_cons,Priority.predict,List.find?_cons] at *
    by_cases h : r.read ⟨.f,row.1⟩ = 1 <;> simp [h,ih,beq_false_of_ne]

/-- Transport an observed spell outcome to either later branch. If its bit
started clear, recovery requires the actual encounter in this segment or
a visit to its unique writer in the continuation. -/
theorem Segment.carry {p : Program} {s : State} {base acc : List Cursor} {out : Outcome}
    {k : Nat} {w : Cursor} {v : Int} (seg : Segment p base out acc s)
    (ok : writers p) (site : (k,w) ∈ sources) (marked : w ∈ marks)
    (seed : s.regs.read ⟨.f,k⟩ = if w ∈ acc then 1 else v) :
    ∃ u, Reachable p s u ∧ u.cursor = some out.dst ∧
      ∀ {xs t}, Path p u xs t →
        t.regs.read ⟨.f,k⟩ = if w ∈ out.encounters ∨ w ∈ xs then 1 else v := by
  induction seg with
  | done pos _ trace _ =>
    refine ⟨_,.refl _,pos,fun {xs t} run => ?_⟩
    by_cases h : w ∈ xs <;> simp [frame ok site run,seed,← trace,h]
  | @step s t c acc pos _ step tail ih =>
    have live : t.cursor.isSome := by cases tail <;> simp_all
    have eq := frame ok site (.more .nil pos step live)
    obtain ⟨u,path,rest⟩ := ih (by
      by_cases same : w = c
      · subst c; simp [eq,emit,marked]
      · unfold emit; split <;> simp [eq,same,seed])
    exact ⟨u,.cons ⟨_,step⟩ path,rest⟩

end Clannad.YukineCast
