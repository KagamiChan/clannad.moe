import Clannad.FreshFlag
import Clannad.Verify

namespace Clannad.Verify.Quiz
open GlobalInvariants

private def clear : Slot := ⟨.g,13⟩
private def achievement : Slot := ⟨.g,109⟩
private def count : Slot := ⟨.g,123⟩

def snapshot (s : State) := (s.regs.read clear, s.regs.read achievement, s.regs.read count)

private def outside (k : Slot) := k != clear && k != achievement && k != count

private def win : Slot := ⟨.f,636⟩
private def answer : Slot := ⟨.f,1089⟩
private def loc (pc : Nat) : Cursor := ⟨7500,pc⟩

private def fence : FreshFlag where
  index := win.index
  writer := (· == loc 427)
  terminal c := c.scene == 7500 && 428 ≤ c.pc
  helper sc := sc == 9600 || sc == 9999

def freshCheck (p : Program) := fence.check p

variable {p : Program} {s t : State} {c : Cursor} {a : Action}

theorem fresh {names : NameMode} (ok : freshCheck p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨7500,416⟩) :
    s.regs.read ⟨.f,636⟩ = 0 :=
  fence.zero ok reach pos (by decide) (by decide)

abbrev Picks := List (Nat × Nat)

/-- Each input records the physical PC as well as its answer. -/
inductive Plays (p : Program) : State → Picks → State → Prop where
  | done (s) : Plays p s [] s
  | auto {s u t xs} : transition p s .advance = some u → Plays p u xs t → Plays p s xs t
  | pick {s u t xs pc i} : s.cursor = some ⟨7500,pc⟩ → transition p s (.choose i) = some u →
      Plays p u xs t → Plays p s ((pc,i)::xs) t

private def play (p : Program) (expected : Int) :
    Nat → Nat → Picks → Option Nat → Int → Bool
  | 0, _, _, _, _ => false
  | fuel+1, pc, xs, last, value =>
    if pc == 595 then xs.isEmpty && value == expected else
    let go := play p expected fuel
    match (p.fetch (loc pc)).map Instr.op with
    | some (.menu k opts) =>
      match xs with
      | [] => false
      | (atPc,i)::rest => pc == atPc && k == answer && opts.size == 3 && i < opts.size &&
          go (pc+1) rest (some i) value
    | some (.test (.bin .eq (.read k) (.lit n)) j) =>
      last.any fun i => k == answer && go (if (i : Int) == n then pc+1 else j) xs last value
    | some (.go j) => go j xs last value
    | some (.nar _) => go (pc+1) xs last value
    | some (.set k (.lit n)) => k != answer && outside k && go (pc+1) xs last (if k == win then n else value)
    | _ => false

private theorem frame {k : Slot} {x : Int} {s t : State}
    (ok : outside k = true) (h : t.regs = s.regs.write k x) : snapshot t = snapshot s := by
  simp [outside] at ok
  simp [snapshot,h,Store.read_write,Ne.symm ok.1.1,Ne.symm ok.1.2,Ne.symm ok.2]

private theorem play_sound {expected value : Int} {fuel pc : Nat} {xs : Picks} {last : Option Nat}
    (ok : play p expected fuel pc xs last value = true) (pos : s.cursor = some (loc pc))
    (known : ∀ i, last = some i → s.regs.read answer = i) (val : s.regs.read win = value) :
    ∃ t, Plays p s xs t ∧ t.cursor = some (loc 595) ∧ t.regs.read win = expected ∧ snapshot t = snapshot s := by
  induction fuel generalizing pc xs last value s with
  | zero => contradiction
  | succ fuel ih =>
    simp only [play] at ok
    split at ok
    · rename_i atJoin
      simp at ok atJoin
      subst pc; rw [ok.1]
      exact ⟨_,.done s,pos,val.trans ok.2,rfl⟩
    split at ok <;> try contradiction
    all_goals rename_i op
    all_goals obtain ⟨ins,f,eq⟩ := Option.map_eq_some.mp op
    all_goals unfold loc at f pos
    · split at ok <;> try contradiction
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨rfl,rfl⟩,sz⟩,lt⟩,pass⟩ := ok
      rename_i i rest
      let t := {s with cursor := some (loc (pc+1)), regs := s.regs.write answer i}
      obtain ⟨u,path,endPos,out,keep⟩ := ih (s := t) pass rfl
        (by simp [t,Store.read_write]) (by simp [t,Store.read_write,show win ≠ answer by decide,val])
      exact ⟨u,.pick pos (by simp [transition,pos,f,eq,execute,guard,lt,t,loc]) path,endPos,out,
        keep.trans (by simp [snapshot,t,Store.read_write,clear,achievement,count,answer])⟩
    · cases last <;> simp [Option.any] at ok
      obtain ⟨rfl,pass⟩ := ok
      obtain ⟨u,path,endPos,out,keep⟩ := ih (s := {s with cursor := some (loc _)}) pass rfl known val
      exact ⟨u,.auto (by simp [transition,pos,f,eq,execute,Expr.eval,known _ rfl,truth,loc]; split <;> simp_all) path,endPos,out,keep⟩
    · obtain ⟨u,path,endPos,out,keep⟩ := ih (s := {s with cursor := some (loc _)}) ok rfl known val
      exact ⟨u,.auto (by simp [transition,pos,f,eq,execute,loc]) path,endPos,out,keep⟩
    · obtain ⟨u,path,endPos,out,keep⟩ := ih (s := {s with cursor := some (loc _)}) ok rfl known val
      exact ⟨u,.auto (by simp [transition,pos,f,eq,execute,loc]) path,endPos,out,keep⟩
    · rename_i k n
      simp only [Bool.and_eq_true,bne_iff_ne] at ok
      let t := {s with cursor := some (loc (pc+1)), regs := s.regs.write k n}
      obtain ⟨u,path,endPos,out,keep⟩ := ih (s := t) ok.2 rfl
        (by simpa [t,Store.read_write,Ne.symm ok.1.1] using known)
        (by by_cases e : k = win <;> simp [t,Store.read_write,val,e,Ne.symm])
      exact ⟨u,.auto (by simp [transition,pos,f,eq,execute,Expr.eval,t,loc]) path,endPos,out,
        keep.trans (frame ok.1.2 rfl)⟩

private theorem append {xs : Picks} {u : State} (h : Plays p s xs t) (tail : Plays p t [] u) :
    Plays p s xs u := by
  induction h with
  | done => exact tail
  | auto a _ ih => exact .auto a (ih tail)
  | pick pos a _ ih => exact .pick pos a (ih tail)

private def helperOK (p : Program) :=
  (p.fetch ⟨9600,2⟩).map Instr.op == some (.call 9600 8) &&
  (p.fetch ⟨9600,8⟩).map Instr.op == some .ret &&
  (p.fetch ⟨9600,3⟩).map Instr.op == some .ret

private theorem helper_return (ok : helperOK p = true) (d : Cursor) (s : State) :
    Plays p {s with cursor := some ⟨9600,2⟩, stack := d::s.stack} [] {s with cursor := some d} := by
  simp only [helperOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,f,x⟩ := Option.map_eq_some.mp ok.1.1
  obtain ⟨_,g,y⟩ := Option.map_eq_some.mp ok.1.2
  obtain ⟨_,h,z⟩ := Option.map_eq_some.mp ok.2
  refine .auto (by simp [transition,f,x,execute]; rfl) ?_
  refine .auto (by simp [transition,g,y,execute]; rfl) ?_
  exact .auto (by simp [transition,h,z,execute]) (.done _)

private def forward (pc hi : Nat) : Op → Bool
  | .test _ j | .go j => pc < j && j ≤ hi
  | .set k _ => k != win && outside k
  | .event _ | .nar _ | .syscom _ => true
  | .call sc j => sc == 9600 && j == 2
  | _ => false

private def span (p : Program) (lo hi : Nat) :=
  (List.range' lo (hi-lo)).all fun j => (p.fetch (loc j)).any (forward j hi ·.op)

private def Same (v s : State) :=
  v.regs.read win = s.regs.read win ∧ snapshot v = snapshot s

private theorem span_sound {lo pc hi : Nat} (calls : helperOK p = true)
    (ok : span p lo hi = true) (lower : lo ≤ pc) (upper : pc ≤ hi)
    (pos : s.cursor = some (loc pc)) :
    ∃ t, Plays p s [] t ∧ t.cursor = some (loc hi) ∧ Same t s := by
  generalize dist : hi-pc = fuel
  induction fuel using Nat.strongRecOn generalizing pc s with
  | ind fuel ih =>
    by_cases atEnd : pc = hi
    · subst pc; exact ⟨_,.done s,pos,⟨rfl,rfl⟩⟩
    have row := List.all_eq_true.mp ok pc (List.mem_range'_1.mpr ⟨lower,by omega⟩)
    cases f : p.fetch (loc pc) <;> simp [f] at row
    rename_i ins
    have step : ∀ (j : Nat) (v : State), pc < j → j ≤ hi →
        Plays p s [] v → v.cursor = some (loc j) → Same v s →
        ∃ t, Plays p s [] t ∧ t.cursor = some (loc hi) ∧ Same t s := by
      intro j v lt le path cur eq
      obtain ⟨t,tail,last,val⟩ := ih (hi-j) (by omega) (pc := j) (by omega) le cur rfl
      exact ⟨t,append path tail,last,⟨val.1.trans eq.1,val.2.trans eq.2⟩⟩
    unfold loc at pos f
    cases op : ins.op <;> simp [op,forward] at row
    all_goals try
      refine step (pc+1) _ (by omega) (by omega) (.auto (by simp [transition,pos,f,op,execute]; rfl) (.done _)) rfl ?_
      first | exact ⟨rfl,rfl⟩ | exact ⟨by simp [Store.read_write,Ne.symm row.1],frame row.2 rfl⟩
    · rename_i e j
      by_cases h : e.eval s.regs = 0
      · exact step j {s with cursor := some (loc j)} row.1 row.2 (.auto (by simp [transition,pos,f,op,execute,h,loc]) (.done _)) rfl ⟨rfl,rfl⟩
      · exact step (pc+1) {s with cursor := some (loc (pc+1))} (by omega) (by omega) (.auto (by simp [transition,pos,f,op,execute,h,loc]) (.done _)) rfl ⟨rfl,rfl⟩
    · rename_i j; exact step j {s with cursor := some (loc j)} row.1 row.2 (.auto (by simp [transition,pos,f,op,execute,loc]) (.done _)) rfl ⟨rfl,rfl⟩
    · rename_i sc j
      obtain ⟨rfl,rfl⟩ := row
      exact step (pc+1) _ (by omega) (by omega)
        (.auto (by simp [transition,pos,f,op,execute,loc]) (helper_return calls (loc (pc+1)) s)) rfl ⟨rfl,rfl⟩

private def fork := Op.test (.bin .eq (.read win) (.lit 0)) 1490

private def endings (p : Program) :=
  helperOK p && span p 595 1455 && span p 1456 1489 && span p 1490 2869 &&
  (p.fetch (loc 1455)).map Instr.op == some fork &&
  (p.fetch (loc 1489)).map Instr.op == some .returnmenu &&
  (p.fetch (loc 2869)).map Instr.op == some (.set ⟨.g,13⟩ (.lit 1))

def result (won : Bool) : Cursor := loc (if won then 2869 else 1489)

def Outcome (p : Program) (won : Bool) (s : State) :=
  s.cursor = some (result won) ∧ ∃ t, transition p s .advance = some t ∧
    (if won then t.regs.read ⟨.g,13⟩ = 1 else t = title p s)

private theorem finish {won : Bool} (ok : endings p = true)
    (pos : s.cursor = some (loc 595)) (val : s.regs.read win = truth won) :
    ∃ t, Plays p s [] t ∧ Outcome p won t ∧ snapshot t = snapshot s := by
  simp only [endings,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨calls,common⟩,bad⟩,good⟩,test⟩,quit⟩,grant⟩ := ok
  obtain ⟨u,path,cur,eq⟩ := span_sound calls common (by decide) (by decide) pos
  obtain ⟨_,f,op⟩ := Option.map_eq_some.mp test
  have flag := eq.1.trans val
  unfold loc at cur f
  cases won
  · obtain ⟨v,tail,last,keep⟩ := span_sound (s := {u with cursor := some (loc 1456)})
      calls bad (by decide) (by decide) rfl
    obtain ⟨_,g,o⟩ := Option.map_eq_some.mp quit
    exact ⟨v,append path (.auto (by simp [transition,cur,f,op,fork,execute,Expr.eval,flag,truth,loc]) tail),
      ⟨last,_,by simp [transition,last,g,o,execute],rfl⟩,keep.2.trans eq.2⟩
  · obtain ⟨v,tail,last,keep⟩ := span_sound (s := {u with cursor := some (loc 1490)})
      calls good (by decide) (by decide) rfl
    obtain ⟨_,g,o⟩ := Option.map_eq_some.mp grant
    refine ⟨v,append path (.auto (by simp [transition,cur,f,op,fork,execute,Expr.eval,flag,truth,loc]) tail),
      ⟨last,_,by simp [transition,last,g,o,execute]; rfl,?_⟩,keep.2.trans eq.2⟩
    simp [Store.read_write,Expr.eval]

/-- Physical prompts at each depth in answer order. The first entry of
each layer belongs to the displayed route. All others are hidden. -/
def second := [419,480,541]
def third := [422,442,462,483,502,522,544,562,580]
def picks (i j k : Nat) : Picks :=
  [(416,i),(second[i]!,j),(third[3*i+j]!,k)]

def check (p : Program) :=
  freshCheck p && endings p && (List.range 3).all fun i => (List.range 3).all fun j =>
    (List.range 3).all fun k =>
      play p (truth (i == 0 && j == 0 && k == 0)) 64 416 (picks i j k) none 0

/-- All 27 input words from every reachable quiz start, with no further
input or interrupt. The clear flag is preserved until the declared ending
instruction, including on repeat plays that already own the clear. -/
theorem check_sound {names : NameMode} (ok : check p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨7500,416⟩) (i j k : Fin 3) :
    ∃ t, Plays p s (picks i j k) t ∧ snapshot t = snapshot s ∧
      Outcome p (i.val == 0 && j.val == 0 && k.val == 0) t := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have pass := ok.2 i i.isLt j j.isLt k k.isLt
  obtain ⟨u,path,cur,val,prev⟩ := play_sound pass pos (by simp) (fresh ok.1.1 reach pos)
  obtain ⟨v,tail,out,keep⟩ := finish ok.1.2 cur val
  exact ⟨v,append path tail,keep.trans prev,out⟩

/-- A forced suffix ends at the first title. Every intermediate instruction
admits advance and rejects interrupt, even with system commands enabled. -/
inductive Settlement (p : Program) : State → State → Prop where
  | title {s} : s.cursor = none → Settlement p s s
  | step {s u t} : transition p s .advance = some u →
      (∀ a, a ≠ .advance → transition p s a = none) →
      Settlement p u t → Settlement p s t

private def credits (p : Program) : Nat → Cursor → List Cursor → Bool
  | 0, _, _ => false
  | n+1, c, stack =>
    let go := credits p n
    let next := {c with pc := c.pc + 1}
    match (p.fetch c).map Instr.op with
    | some .returnmenu => true
    | some (.test _ j) => go next stack && go {c with pc := j} stack
    | some (.go j) => go {c with pc := j} stack
    | some (.set k _) => outside k && go next stack
    | some (.event _) | some (.syscom _) => go next stack
    | some (.call sc j) => go ⟨sc,j⟩ (next::stack)
    | some .ret => match stack with
      | [] => false
      | d::ds => go d ds
    | _ => false

private theorem redraw (mode : p.mode = ⟨.g,1007⟩) (s : State) :
    snapshot (title p s) = snapshot s := by
  simp [snapshot,title,titleUpdate_read_ne (p := p) (r := clear) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := achievement) (by rw [mode]; decide),
    titleUpdate_read_ne (p := p) (r := count) (by rw [mode]; decide)]
  simp [clear,achievement,count,Store.read_persistent]

private theorem credits_sound {fuel : Nat} {stack : List Cursor}
    (mode : p.mode = ⟨.g,1007⟩) (ok : credits p fuel c stack = true)
    (pos : s.cursor = some c) (stk : ∃ rest, s.stack = stack ++ rest) :
    ∃ t, Settlement p s t ∧ snapshot t = snapshot s := by
  induction fuel generalizing c s stack with
  | zero => contradiction
  | succ n ih =>
    simp only [credits] at ok
    split at ok <;> try contradiction
    all_goals rename_i op
    all_goals obtain ⟨ins,f,eq⟩ := Option.map_eq_some.mp op
    all_goals try simp only [Bool.and_eq_true] at ok
    all_goals have prepend : ∀ {u}, transition p s .advance = some u →
        (∃ t, Settlement p u t ∧ snapshot t = snapshot u) → snapshot u = snapshot s →
        ∃ t, Settlement p s t ∧ snapshot t = snapshot s :=
      fun step ⟨t,path,h⟩ keep => ⟨t,.step step
        (by intro a ne; cases a <;> first | contradiction | simp [transition,pos,f,eq,execute])
        path,h.trans keep⟩
    · exact prepend (by simp [transition,pos,f,eq,execute])
        ⟨_,.title rfl,rfl⟩ (redraw mode s)
    · rename_i e j
      by_cases h : e.eval s.regs = 0
      · refine prepend (u := {s with cursor := some _}) (by simp [transition,pos,f,eq,execute,h] <;> rfl) (ih ok.2 rfl stk) rfl
      · refine prepend (u := {s with cursor := some _}) (by simp [transition,pos,f,eq,execute,h] <;> rfl) (ih ok.1 rfl stk) rfl
    · refine prepend (u := {s with cursor := some _}) (by simp [transition,pos,f,eq,execute] <;> rfl) (ih ok rfl stk) rfl
    · refine prepend (u := {s with cursor := some _, regs := s.regs.write _ _}) (by simp [transition,pos,f,eq,execute] <;> rfl) (ih ok.2 rfl stk) (frame ok.1 rfl)
    · refine prepend (u := {s with cursor := some _}) (by simp [transition,pos,f,eq,execute] <;> rfl) (ih ok rfl stk) rfl
    · refine prepend (u := {s with cursor := some _, syscomEnabled := _}) (by simp [transition,pos,f,eq,execute] <;> rfl) (ih ok rfl stk) rfl
    · obtain ⟨rest,h⟩ := stk
      refine prepend (u := {s with cursor := some _, stack := _ :: s.stack}) (by simp [transition,pos,f,eq,execute] <;> rfl)
        (ih ok rfl ⟨rest,by simp [h]⟩) rfl
    · split at ok <;> try contradiction
      obtain ⟨rest,h⟩ := stk
      refine prepend (u := {s with cursor := some _, stack := _}) (by simp [transition,pos,f,eq,execute,h] <;> rfl) (ih ok rfl ⟨rest,rfl⟩) rfl

private def guardOp := Op.test (.bin .eq (.read achievement) (.lit 0)) 2873
private def increment := Op.set count (.bin .add (.read count) (.lit 1))

private def grants (p : Program) :=
  (p.fetch (loc 2869)).map Instr.op == some (.set clear (.lit 1)) &&
  (p.fetch (loc 2870)).map Instr.op == some guardOp &&
  (p.fetch (loc 2871)).map Instr.op == some (.set achievement (.lit 1)) &&
  (p.fetch (loc 2872)).map Instr.op == some increment &&
  credits p 52 (loc 2873) []

def award (x : Int × Int × Int) : Int × Int × Int :=
  (1,1,if x.2.1 = 0 then x.2.2 + 1 else x.2.2)

private theorem grant {s : State} (mode : p.mode = ⟨.g,1007⟩) (ok : grants p = true)
    (pos : s.cursor = some (loc 2869)) (bit : s.regs.read achievement = 0 ∨ s.regs.read achievement = 1) :
    ∃ t, Settlement p s t ∧ snapshot t = award (snapshot s) := by
  simp only [grants,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,tail⟩ := ok
  obtain ⟨_,f,x⟩ := Option.map_eq_some.mp a
  obtain ⟨_,g,y⟩ := Option.map_eq_some.mp b
  obtain ⟨_,h,z⟩ := Option.map_eq_some.mp d
  obtain ⟨_,i,w⟩ := Option.map_eq_some.mp e
  unfold loc at pos f g h i
  let r := s.regs.write clear 1
  let u := r.write achievement 1
  let v := u.write count (u.read count + 1)
  have start : ∀ {t}, Settlement p {s with regs := r, cursor := some (loc 2870)} t →
      Settlement p s t := .step (by simp [transition,pos,f,x,execute,Expr.eval,r,loc])
        (by intro a ne; cases a <;> first | contradiction | simp [transition,pos,f,x,execute])
  have keep : r.read achievement = s.regs.read achievement := by
    simp [r,Store.read_write,achievement,clear]
  rcases bit with zero|one
  · obtain ⟨t,path,eq⟩ := credits_sound (s := {s with regs := v, cursor := some (loc 2873)})
      mode tail rfl ⟨_,rfl⟩
    refine ⟨t,start (.step (u := {s with regs := r, cursor := some (loc 2871)})
      (by simp [transition,loc,g,y,guardOp,execute,Expr.eval,keep,zero,truth])
      (by intro a ne; cases a <;> first | contradiction | simp [transition,loc,g,y,guardOp,execute])
      (.step (u := {s with regs := u, cursor := some (loc 2872)})
        (by simp [transition,loc,h,z,execute,Expr.eval,u])
        (by intro a ne; cases a <;> first | contradiction | simp [transition,loc,h,z,execute])
        (.step (by simp [transition,loc,i,w,increment,execute,Expr.eval,v])
          (by intro a ne; cases a <;> first | contradiction | simp [transition,loc,i,w,increment,execute])
          path))),eq.trans ?_⟩
    simp [snapshot,award,v,u,r,Store.read_write,zero,clear,count,achievement] at *
  · obtain ⟨t,path,eq⟩ := credits_sound (s := {s with regs := r, cursor := some (loc 2873)})
      mode tail rfl ⟨_,rfl⟩
    refine ⟨t,start (.step (by simp [transition,loc,g,y,guardOp,execute,Expr.eval,keep,one,truth])
      (by intro a ne; cases a <;> first | contradiction | simp [transition,loc,g,y,guardOp,execute])
      path),eq.trans ?_⟩
    simp [snapshot,award,r,Store.read_write,one,clear,count,achievement] at *

private def safe (sc pc : Nat) := sc != 7500 || pc < 2870 || 2871 < pc
private def untouched (k : Slot) (_ : Option Expr) := k != clear && k != achievement

private def row (sc pc : Nat) (i : Instr) :=
  if sc == 7500 && pc == 2869 then i.op == .set clear (.lit 1)
  else if sc == 7500 && pc == 2870 then i.op == guardOp
  else if sc == 7500 && pc == 2871 then i.op == .set achievement (.lit 1)
  else writes untouched i.op && edges sc pc safe safe i.op

private def nar (sc b n : Nat) := sc != 7500 || b+n ≤ 2869 || 2871 < b

def census (p : Program) := checkProgramAt p row nar

private theorem inspected {i : Instr} (ok : census p = true) (f : p.fetch c = some i) :
    row c.scene c.pc i = true :=
  checkProgramAt_sound ok (by
    intro sc b n q pass lo hi _ _
    simp [row,nar,safe,writes,edges] at pass ⊢
    by_cases hs : sc = 7500 <;> simp [hs] at pass ⊢ <;> (try split) <;> omega) f

def bridge (p : Program) := p.mode == ⟨.g,1007⟩ && grants p && census p

theorem sole_writers {i : Instr} (ok : census p = true) (f : p.fetch c = some i) :
    (i.op.destination = some ⟨.g,13⟩ → c = loc 2869) ∧
    (i.op.destination = some ⟨.g,109⟩ → c = loc 2871) := by
  have h := inspected ok f
  obtain ⟨sc,pc⟩ := c
  unfold row at h
  split at h <;> try split at h <;> try split at h
  all_goals simp only [Bool.and_eq_true,beq_iff_eq] at *
  all_goals try rw [h]; simp_all [loc,guardOp,Op.destination,clear,achievement]
  cases op : i.op <;> simp [op,writes,untouched,Op.destination,clear,achievement] at h ⊢ <;> simp_all

theorem Settlement.idle (h : Settlement p s t) : t.cursor = none := by
  induction h with
  | title h => exact h
  | step _ _ _ ih => exact ih

private theorem Settlement.next {u : State} (path : Settlement p s u) (busy : s.cursor ≠ none)
    (step : Step p s t) : Settlement p t u := by
  cases path with
  | title h => contradiction
  | step first only tail =>
    obtain ⟨a,move⟩ := step
    by_cases yes : a = .advance
    · rw [yes,first] at move
      cases move
      exact tail
    · simp [only a yes] at move

private def paired (s : State) := s.regs.read clear = s.regs.read achievement

private def boundary (s : State) := paired s ∧
  (∀ c, s.cursor = some c → safe c.scene c.pc = true) ∧
  ∀ d ∈ s.stack, safe d.scene d.pc = true

private def stable (p : Program) (s : State) :=
  boundary s ∨ ∃ t, Settlement p s t ∧ paired t

private theorem step_boundary (ok : bridge p = true)
    (bit : s.regs.read achievement = 0 ∨ s.regs.read achievement = 1)
    (pre : boundary s) (step : Step p s t) : stable p t := by
  simp only [bridge,Bool.and_eq_true,beq_iff_eq] at ok
  rcases splitStep step with ⟨e,_,_,rfl⟩ | ⟨c,i,a,pos,f,run⟩
  · exact .inl ⟨by simpa [paired,clear,achievement,Store.read_persistent] using pre.1,
      by simp [safe],by simp⟩
  have law := inspected ok.2 f
  have active := pre.2.1 c pos
  by_cases grantPc : c.scene = 7500 ∧ c.pc = 2869
  · have here : c = loc 2869 := by cases c; simp_all [loc]
    obtain ⟨u,path,eq⟩ := grant ok.1.1 ok.1.2 (pos.trans (congrArg some here)) bit
    exact .inr ⟨_,path.next (by simp [pos]) step,
      (congrArg Prod.fst eq).trans (congrArg (fun x => x.2.1) eq).symm⟩
  have other : writes untouched i.op = true ∧ edges c.scene c.pc safe safe i.op = true := by
    simp [safe] at active
    simp [row,grantPc,show ¬(c.scene = 7500 ∧ c.pc = 2870) by omega,
      show ¬(c.scene = 7500 ∧ c.pc = 2871) by omega] at law
    exact law
  cases transfer run other.1 other.2 with
  | exit =>
    have eq := redraw ok.1.1 s
    exact .inl ⟨(congrArg Prod.fst eq).trans (pre.1.trans (congrArg (fun x => x.2.1) eq).symm),
      by simp [title],by simp [title]⟩
  | pop d rest stk =>
    exact .inl ⟨pre.1,by simpa using pre.2.2 d (by simp [stk]),
      fun x hx => pre.2.2 x (by simp [stk,hx])⟩
  | move d stk r sys dst stack change =>
    refine .inl ⟨?_,by simpa using dst,fun x hx => (stack x hx).elim (pre.2.2 x) id⟩
    rcases change with rfl | ⟨k,v,e,allowed,_,rfl⟩
    · exact pre.1
    simp [untouched] at allowed
    simpa [paired,Store.read_write,Ne.symm allowed.1,Ne.symm allowed.2] using pre.1

/-- Even with arbitrary interrupts and title entries, an incomplete grant
can only advance along the forced suffix. It cannot reach a split title. -/
theorem title_flags {names : NameMode} (ok : bridge p = true) (mono : checkMonotone p = true)
    (reach : Reachable p {names} s) (idle : s.cursor = none) :
    s.regs.read ⟨.g,13⟩ = s.regs.read ⟨.g,109⟩ := by
  have inv : stable p s := by
    refine reachableIndFrom reach (.inl ⟨rfl,by simp,by simp⟩) ?_
    intro u v hu step prev
    rcases prev with base | ⟨t,path,eq⟩
    · exact step_boundary ok ((checkMonotone_sound mono).2 names hu achievement (by decide)) base step
    cases path with
    | title h =>
      rcases splitStep step with ⟨e,_,_,rfl⟩ | ⟨_,_,_,pos,_⟩
      · exact .inl ⟨by simpa [paired,clear,achievement,Store.read_persistent] using eq,
          by simp [safe],by simp⟩
      · simp [h] at pos
    | step first only tail =>
      have busy : u.cursor ≠ none := by intro h; simp [transition,h,enterTitle] at first
      exact .inr ⟨_,(Settlement.step first only tail).next busy step,eq⟩
  rcases inv with base | ⟨_,path,eq⟩
  · exact base.1
  cases path with
  | title => exact eq
  | step first => simp [transition,idle,enterTitle] at first

/-- All three answers are consumed before settlement. The observed count
changes exactly on the first win. A loss preserves all three registers. -/
theorem durable {names : NameMode} (ok : check p = true) (closed : bridge p = true)
    (mono : checkMonotone p = true) (reach : Reachable p {names} s)
    (pos : s.cursor = some ⟨7500,416⟩) (i j k : Fin 3) :
    let won := i.val == 0 && j.val == 0 && k.val == 0
    ∃ u t, Plays p s (picks i j k) u ∧ u.cursor = some (result won) ∧
      Settlement p u t ∧ snapshot t = if won then award (snapshot s) else snapshot s := by
  obtain ⟨u,path,keep,cur,_⟩ := check_sound ok reach pos i j k
  simp only [bridge,Bool.and_eq_true,beq_iff_eq] at closed
  generalize hw : (i.val == 0 && j.val == 0 && k.val == 0) = won at *
  cases won
  · have quit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    simp only [endings,Bool.and_eq_true,beq_iff_eq] at quit
    obtain ⟨_,f,x⟩ := Option.map_eq_some.mp quit.1.2
    change u.cursor = some (loc 1489) at cur
    refine ⟨u,title p u,path,cur,.step (by simp [transition,cur,f,x,execute])
      (by intro a ne; cases a <;> first | contradiction | simp [transition,cur,f,x,execute])
      (.title rfl),(redraw closed.1.1 u).trans keep⟩
  · have bit := (checkMonotone_sound mono).2 names reach achievement (by decide)
    have same : u.regs.read achievement = s.regs.read achievement := congrArg (fun x => x.2.1) keep
    obtain ⟨t,suffix,eq⟩ := grant closed.1.1 closed.1.2 cur (by rwa [same])
    exact ⟨u,t,path,cur,suffix,eq.trans (congrArg award keep)⟩

end Clannad.Verify.Quiz
