import Clannad.FreshFlag
import Clannad.Verify.GuidanceDispatch

namespace Clannad.Verify.Baseball
open GlobalInvariants

private abbrev g := Slot.mk .g
private abbrev f := Slot.mk .f
private abbrev credits (pc : Nat) : Cursor := ⟨9999,pc⟩

private def writer (sc pc : Nat) (i : Instr) :=
  (i.op.destination != some (g 42) || (sc == 9999 && pc == 55 && i.op == .set (g 42) (.lit 1))) &&
  (i.op.destination != some (g 119) || (sc == 9999 && pc == 57 && i.op == .set (g 119) (.lit 1)))

def writers (p : Program) :=
  p.mode != g 42 && p.mode != g 119 && p.mode != g 123 &&
  checkProgramAt p writer (fun _ _ _ => true)

theorem sole_writers {p : Program} (ok : writers p) {c : Cursor} {i : Instr}
    (fetch : p.fetch c = some i) :
    (i.op.destination = some (g 42) → c = credits 55 ∧ i.op = .set (g 42) (.lit 1)) ∧
    (i.op.destination = some (g 119) → c = credits 57 ∧ i.op = .set (g 119) (.lit 1)) := by
  have h := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 (by intros; rfl) fetch
  cases c <;> simp [writer,credits,and_assoc] at h ⊢
  exact ⟨fun e => h.1.resolve_left (fun n => n e),fun e => h.2.resolve_left (fun n => n e)⟩

private def award : Nat → Op
  | 52 => .event .credits
  | 53 => .syscom false
  | 54 => .syscom true
  | 55 => .set (g 42) (.lit 1)
  | 56 => .test (.bin .eq (.read (g 119)) (.lit 0)) 59
  | 57 => .set (g 119) (.lit 1)
  | 58 => .set (g 123) (.bin .add (.read (g 123)) (.lit 1))
  | 59 => .test (.bin .eq (.read (g 123)) (.lit 21)) 61
  | 60 => .set (g 102) (.lit 1)
  | 61 => .set (g 1004) (.lit 1)
  | 62 => .set (g 1005) (.lit 1)
  | 63 => .set (g 1006) (.lit 2)
  | _ => .returnmenu

def grant (p : Program) :=
  (List.range' 52 13).all fun pc => (p.fetch (credits pc)).map Instr.op == some (award pc)

/-- Every instruction before the title is forced, even with system commands enabled. -/
inductive Forced (p : Program) : State → State → Prop where
  | done {s} : Forced p s s
  | step {s t u} : transition p s .advance = some t → transition p s .interrupt = none →
      Forced p t u → Forced p s u

def Granted (r z : Store) :=
  z.read (g 42) = 1 ∧ z.read (g 119) = 1 ∧ z.read (g 123) = r.read (g 123) + (1 - r.read (g 119))

def Finishes (p : Program) (s : State) (r : Store) :=
  ∃ u, Forced p s u ∧ u.cursor = none ∧ Granted r u.regs

private theorem force {p : Program} (ok : grant p) {s t : State} {r : Store} {pc : Nat}
    (pos : s.cursor = some (credits pc)) (mem : pc ∈ List.range' 52 13)
    (step : execute p s (credits pc) (award pc) .advance = some t)
    (off : execute p s (credits pc) (award pc) .interrupt = none)
    (tail : Finishes p t r) : Finishes p s r := by
  have eq := eq_of_beq (List.all_eq_true.mp ok pc mem)
  cases fetch : p.fetch (credits pc) <;> simp [fetch] at eq
  let ⟨u,run,res⟩ := tail
  exact ⟨u,.step (by simpa [transition,pos,fetch,eq] using step)
    (by simpa [transition,pos,fetch,eq] using off) run,res⟩

private theorem finish {p : Program} (ok : grant p) (w : writers p) {s : State} {r : Store}
    (pos : s.cursor = some (credits 59)) (h : Granted r s.regs) :
    Finishes p s r := by
  refine force ok pos (by decide) rfl rfl ?_
  split
  all_goals try refine force (pc := 60) ok rfl (by decide) rfl rfl ?_
  all_goals refine force (pc := 61) ok rfl (by decide) rfl rfl ?_
  all_goals refine force (pc := 62) ok rfl (by decide) rfl rfl ?_
  all_goals refine force (pc := 63) ok rfl (by decide) rfl rfl ?_
  all_goals refine force (pc := 64) ok rfl (by decide) rfl rfl ⟨_,.done,rfl,?_⟩
  all_goals simp [writers] at w
  all_goals simpa [Granted,title,titleUpdate_read_ne (Ne.symm w.1.1.1),
    titleUpdate_read_ne (Ne.symm w.1.1.2),titleUpdate_read_ne (Ne.symm w.1.2),
    Store.read_persistent,Store.read_write,g] using h

theorem grant_sound {p : Program} (ok : grant p) (w : writers p) {s : State}
    (pos : s.cursor = some (credits 52))
    (bit : s.regs.read (g 119) = 0 ∨ s.regs.read (g 119) = 1) : Finishes p s s.regs := by
  refine force ok pos (by decide) rfl rfl ?_
  refine force (pc := 53) ok rfl (by decide) rfl rfl ?_
  refine force (pc := 54) ok rfl (by decide) rfl rfl ?_
  refine force (pc := 55) ok rfl (by decide) rfl rfl ?_
  refine force (pc := 56) ok rfl (by decide) rfl rfl ?_
  rcases bit with h | h <;> simp [Expr.eval,Store.read_write,g,show s.regs.read ⟨.g,119⟩ = _ from h,truth]
  · refine force (pc := 57) ok rfl (by decide) rfl rfl ?_
    refine force (pc := 58) ok rfl (by decide) rfl rfl ?_
    exact finish ok w rfl (by simp [Granted,Expr.eval,Store.read_write,g,h])
  exact finish ok w rfl (by simp [Granted,Store.read_write,g,h])

open GuidanceDispatch

private def protectedSlot (k : Slot) :=
  k == f 0 || k == f 838 || k == g 42 || k == g 119 || k == g 123

def Frame (s t : State) :=
  ∀ k, protectedSlot k → t.regs.read k = s.regs.read k

private theorem frame {p : Program} {s t : State} {i : Instr} {c d : Cursor} {a : Action}
    (cur : s.cursor = some c) (fetch : p.fetch c = some i)
    (safe : i.op.destination.all (fun k => !protectedSlot k))
    (step : transition p s a = some t) (dst : t.cursor = some d) : Frame s t := by
  simp [transition,cur,fetch] at step
  revert safe dst
  apply execute_cases (motive := fun o _ u =>
    o.destination.all (fun k => !protectedSlot k) → u.cursor = some d → Frame s u) step <;>
    intros
  all_goals simp only [Frame,Op.destination,Option.all_some,Bool.not_eq_true'] at * <;> intros <;> try trivial
  all_goals first | contradiction | split <;> simp_all [title] | rw [Store.read_write,if_neg (by rintro rfl; simp_all)]

abbrev Transcript := List (Cursor × Action)

/-- Project automatic execution onto the two scene transfers and every
run conceded. In particular a compensating change to a later play must
not hide the disappearance of an earlier scoring site. -/
private def marked (op : Op) :=
  op.destination == some (f 851) || op == .jump 429 0 || op == .call 9999 52

private def record (c : Cursor) (op : Op) (xs : Transcript) :=
  if marked op then (c,Action.advance)::xs else xs

private def consume (c : Cursor) (op : Op) (xs : Transcript) : Option Transcript :=
  if marked op then
    match xs with
    | (m,.advance)::ys => if c == m then some ys else none
    | _ => none
  else some xs

private theorem consume_sound {c : Cursor} {op : Op} {xs ys : Transcript}
    (ok : consume c op xs = some ys) : xs = record c op ys := by
  unfold consume at ok
  split at ok <;> simp_all [record]
  split at ok <;> simp_all

/-- Exact menu choices, scoring writes and transfers in execution order. -/
inductive Run (p : Program) : State → Transcript → State → Prop where
  | stop {s} : Run p s [] s
  | next {s t u xs c i} : s.cursor = some c → p.fetch c = some i →
      transition p s .advance = some t → Run p t xs u → Run p s (record c i.op xs) u
  | pick {s t u xs c j} : s.cursor = some c → transition p s (.choose j) = some t →
      Run p t xs u → Run p s ((c,.choose j)::xs) u

def Holds (facts regs : Store) := ∀ kv ∈ facts, regs.read kv.1 = kv.2

private def walk (p : Program) (dst : Cursor) (post : Store) :
    Nat → Transcript → Cursor → List Cursor → Store → Bool
  | 0, _, _, _, _ => false
  | n+1, xs, c, ks, r =>
    if c == dst then xs.isEmpty && post.all fun (k,v) => r.lookup k == some v
    else (p.fetch c).any fun i =>
      i.op.destination.all (fun k => !protectedSlot k) &&
      ((consume c i.op xs).any (fun ys => follow (walk p dst post n ys) c ks r i.op) ||
        match i.op, xs with
        | .menu k opts, (m,.choose j)::ys => c == m && opts.size == 2 && j < 2 &&
          walk p dst post n ys ⟨c.scene,c.pc+1⟩ ks (put r k (some j))
        | _, _ => false)

private theorem walk_sound {p : Program} {dst c : Cursor} {post r : Store} {s : State}
    {xs : Transcript} {n : Nat} {ks base : List Cursor} (ok : walk p dst post n xs c ks r)
    (cur : s.cursor = some c) (stack : s.stack = ks ++ base) (h : Knows r s.regs) :
    ∃ u, Run p s xs u ∧ u.cursor = some dst ∧ Holds post u.regs ∧ Frame s u := by
  induction n generalizing xs s c ks r with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · simp at ok
      rename_i eq
      exact ⟨s,ok.1.symm ▸ .stop,by rwa [← eq_of_beq eq],fun ⟨k,v⟩ m => h k v (ok.2 k v m),
        fun _ _ => rfl⟩
    cases fetch : p.fetch c <;> simp only [fetch,Option.any_none,Option.any_some,
      Bool.and_eq_true,Bool.or_eq_true] at ok
    · contradiction
    rename_i i
    obtain ⟨safe,auto | pick⟩ := ok
    · cases consumed : consume c i.op xs <;> simp [consumed] at auto
      obtain ⟨t,step,_,_,_,pass,pos,stk,reg⟩ := follow_sound fetch auto cur stack h
      obtain ⟨u,run,last,proof,same⟩ := ih pass pos stk reg
      rw [consume_sound consumed]
      exact ⟨u,.next cur fetch step run,last,proof,fun k hk =>
        (same k hk).trans (frame cur fetch safe step pos k hk)⟩
    split at pick <;> simp at pick
    rename_i k opts m j ys op
    obtain ⟨⟨⟨rfl,size⟩,lt⟩,pass⟩ := pick
    let t := {s with cursor := some ⟨c.scene,c.pc+1⟩,regs := s.regs.write k j}
    have step : transition p s (.choose j) = some t := by
      simp [transition,cur,fetch,op,execute,guard,size,lt,t]
    obtain ⟨u,run,last,proof,same⟩ := ih (s := t) pass rfl stack (put_sound h k (by simp))
    exact ⟨u,.pick cur step run,last,proof,fun l hl =>
      (same l hl).trans (frame cur fetch safe step (d := ⟨c.scene,c.pc+1⟩) rfl l hl)⟩

structure Roster where
  yoshino : Bool
  fuko : Bool

/-- Answers to unavailable questions are erased from both the transcript and roster. -/
structure Answers where
  invite : Bool
  stop : Bool
  act : Bool

def recruit (met helped : Bool) (a : Answers) : Roster :=
  ⟨helped && a.act, met && a.invite && a.stop⟩

def recruitmentTrace (met helped : Bool) (a : Answers) : Transcript :=
  let pick : Nat → Bool → Cursor × Action := fun pc yes => (Cursor.mk 428 pc, .choose (if yes then 0 else 1))
  (if met then [pick 190 a.invite] else []) ++
  (if met && a.invite then [pick 280 a.stop] else []) ++
  (if helped then [pick 416 a.act] else []) ++ [(⟨428,554⟩,.advance)]

def Roster.start (r : Roster) : Store :=
  [(f 845,truth r.yoshino),(f 846,truth r.fuko),(f 847,truth r.yoshino),
   (f 848,0),(f 849,0),(f 850,0),(f 851,0)]

def Roster.cancel (r : Roster) := !r.yoshino && !r.fuko
def Roster.sub (r : Roster) := r.yoshino && !r.fuko

/-- The two scoring phases add to the deficit. The first
uses F850, the second uses F847 and F846. Cancellation skips both. -/
def Roster.deficit (r : Roster) :=
  if r.cancel then 0 else truth r.sub + truth (!r.yoshino || r.sub)

def Roster.finish (r : Roster) : Store :=
  [(f 845,truth r.yoshino),(f 846,truth r.fuko),(f 847,truth r.yoshino),
   (f 848,truth (!r.yoshino)),(f 849,truth r.cancel),(f 850,truth r.sub),(f 851,r.deficit)]

def Roster.exit (r : Roster) : Cursor :=
  if r.cancel then ⟨429,670⟩ else if r.deficit > 0 then ⟨429,1651⟩ else credits 52

def Roster.plays (r : Roster) : Transcript :=
  let atPc := fun pc => (Cursor.mk 429 pc, Action.advance)
  if r.cancel then [] else
    (if r.sub then [atPc 1431] else []) ++
    (if !r.yoshino then [atPc 1469] else if r.sub then [atPc 1496] else [atPc 1767])

theorem classification (r : Roster) :
    (r.exit = credits 52 ↔ r.yoshino ∧ r.fuko) ∧
    (r.exit = ⟨429,670⟩ ↔ ¬r.yoshino ∧ ¬r.fuko) ∧
    (r.deficit = 1 ↔ ¬r.yoshino ∧ r.fuko) ∧
    (r.deficit = 2 ↔ r.yoshino ∧ ¬r.fuko) := by
  rcases r with ⟨_ | _, _ | _⟩ <;> decide

private def fresh (i : Nat) : FreshFlag where
  index := i
  terminal c := (c.scene == 428 && 297 ≤ c.pc) || c.scene == 429
  helper sc := sc == 9999
  jumps := true
  writer _ := true
  value := if i == 851 then .bin .add (.read (f 851)) (.lit 1) else .lit 1

private def watched (k : Slot) := k == f 128 || k == f 610 || k == g 53 || k == f 0 || k == g 119

private def initial (met helped : Bool) : Store :=
  (f 128,truth met)::(f 610,truth helped)::(Roster.mk false false).start

private def both (q : Bool → Bool) := q false && q true

def invitations (p : Program) :=
  both fun met => both fun helped => both fun invite => both fun stop => both fun act =>
    let a : Answers := ⟨invite,stop,act⟩
    walk p ⟨429,0⟩ (recruit met helped a).start 800 (recruitmentTrace met helped a) ⟨428,0⟩ [] (initial met helped)

def game (p : Program) :=
  both fun y => both fun b =>
    let r := Roster.mk y b
    walk p r.exit r.finish 1800 r.plays ⟨429,0⟩ [] r.start

def entry (p : Program) :=
  FlagBits.audit watched p && (List.range' 845 7).all fun i => (fresh i).check p

private def exits (p : Program) :=
  (p.fetch ⟨429,670⟩).map Instr.op == some .returnmenu &&
  (p.fetch ⟨429,1651⟩).map Instr.op == some .returnmenu

def check (p : Program) :=
  entry p && invitations p && game p && writers p && grant p && exits p

private theorem both_elim {q : Bool → Bool} (h : both q) (b : Bool) : q b := by
  cases b <;> simp_all [both]

private theorem known {r regs : Store} (h : Holds r regs) : Knows r regs := by
  induction r with
  | nil => simp [Knows]
  | cons kv r ih =>
    intro k v eq
    obtain ⟨j,n⟩ := kv
    simp only [List.lookup_cons] at eq
    split at eq
    · exact h (k,v) (by simp_all)
    · exact ih (fun x m => h x (.tail _ m)) k v eq

private theorem zero {p : Program} {s : State} {names : NameMode}
    (ok : entry p) (reach : Reachable p {names} s) (pos : s.cursor = some ⟨428,0⟩) :
    Holds (Roster.mk false false).start s.regs := by
  have z (i : Nat) (mem : i ∈ List.range' 845 7) := (fresh i).zero
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i mem) reach pos rfl rfl
  simp [Holds,Roster.start,truth]
  repeat' first | constructor | exact z _ (by decide)

private theorem bit {v : Int} (h : v = 0 ∨ v = 1) : v = truth (v == 1) := by
  rcases h with rfl | rfl <;> decide

def plan (s : State) (a : Answers) :=
  recruit (s.regs.read (f 128) == 1) (s.regs.read (f 610) == 1) a

def transcript (s : State) (a : Answers) :=
  recruitmentTrace (s.regs.read (f 128) == 1) (s.regs.read (f 610) == 1) a

theorem recruitment {p : Program} {s : State} {names : NameMode}
    (ok : entry p) (pass : invitations p) (reach : Reachable p {names} s)
    (pos : s.cursor = some ⟨428,0⟩) (a : Answers) :
    ∃ t, Run p s (transcript s a) t ∧ t.cursor = some ⟨429,0⟩ ∧
      Holds (plan s a).start t.regs ∧ Frame s t := by
  have bits := FlagBits.binary (Bool.and_eq_true_iff.mp ok).1 reach
  have start : Holds (initial (s.regs.read (f 128) == 1) (s.regs.read (f 610) == 1)) s.regs := by
    simp only [initial,Holds,List.forall_mem_cons]
    exact ⟨bit (bits _ rfl),bit (bits _ rfl),zero ok reach pos⟩
  exact walk_sound (both_elim (both_elim (both_elim (both_elim (both_elim pass
    (s.regs.read (f 128) == 1)) (s.regs.read (f 610) == 1)) a.invite) a.stop) a.act)
    pos (base := s.stack) rfl (known start)

theorem scoring {p : Program} (ok : game p) {s : State} (r : Roster)
    (pos : s.cursor = some ⟨429,0⟩) (h : Holds r.start s.regs) :
    ∃ t, Run p s r.plays t ∧ t.cursor = some r.exit ∧ Holds r.finish t.regs ∧ Frame s t :=
  walk_sound (both_elim (both_elim ok r.yoshino) r.fuko) pos (base := s.stack) rfl (known h)

private theorem loss {p : Program} (w : writers p) {s : State} {c : Cursor}
    (pos : s.cursor = some c) (op : (p.fetch c).map Instr.op = some .returnmenu) :
    transition p s .advance = some (title p s) ∧
    ∀ i ∈ [42,119,123], (title p s).regs.read (g i) = s.regs.read (g i) := by
  cases fetch : p.fetch c <;> simp [fetch] at op
  refine ⟨by simp [transition,pos,fetch,op,execute],fun i mem => ?_⟩
  have ne : g i ≠ p.mode := by
    simp [writers] at w
    simp at mem
    rcases mem with rfl | rfl | rfl <;> apply Ne.symm <;> simp_all
  simp [title,titleUpdate_read_ne ne,Store.read_persistent]

/-- Any fresh-title reachable April 28 entry, including re-entries after
interruptions in earlier runs. Play the available menus without interrupting.
At either bad exit the three persistent registers survive unchanged. On a
win even an attempted interrupt cannot split the credits grant. -/
theorem check_sound {p : Program} {s : State} {names : NameMode}
    (ok : check p) (reach : Reachable p {names} s) (pos : s.cursor = some ⟨428,0⟩)
    (a : Answers) :
    let r := plan s a
    ∃ t u, Run p s (transcript s a) t ∧ t.cursor = some ⟨429,0⟩ ∧ Holds r.start t.regs ∧
      Run p t r.plays u ∧ u.cursor = some r.exit ∧ Holds r.finish u.regs ∧ Frame s u ∧
      if r.exit = credits 52 then Finishes p u s.regs else
        transition p u .advance = some (title p u) ∧
        ∀ i ∈ [42,119,123], (title p u).regs.read (g i) = s.regs.read (g i) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨e,i⟩,m⟩,w⟩,grantOK⟩,out⟩ := ok
  obtain ⟨t,first,mid,h,x⟩ := recruitment e i reach pos a
  obtain ⟨u,second,last,result,y⟩ := scoring m (plan s a) mid h
  have same : Frame s u := fun k hk => (y k hk).trans (x k hk)
  refine ⟨t,u,first,mid,h,second,last,result,same,?_⟩
  split
  · rename_i win
    have b := FlagBits.binary (Bool.and_eq_true_iff.mp e).1 reach (g 119) rfl
    rw [← same (g 119) rfl] at b
    obtain ⟨v,run,endPos,totals⟩ := grant_sound grantOK w (last.trans (congrArg some win)) b
    exact ⟨v,run,endPos,by simpa [Granted,same (g 119) rfl,same (g 123) rfl] using totals⟩
  have op : (p.fetch (plan s a).exit).map Instr.op = some .returnmenu := by
    simp only [exits,Bool.and_eq_true,beq_iff_eq] at out
    unfold Roster.exit at *
    split
    · exact out.1
    split
    · exact out.2
    · simp_all
  obtain ⟨step,preserve⟩ := loss w last op
  refine ⟨step,fun j mem => (preserve j mem).trans (same _ ?_)⟩
  simp at mem
  rcases mem with rfl | rfl | rfl <;> rfl

end Clannad.Verify.Baseball
