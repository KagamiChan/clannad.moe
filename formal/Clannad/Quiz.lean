import Clannad.GlobalInvariants
import Clannad.Verify

namespace Clannad.Verify.Quiz
open GlobalInvariants

private def clear : Slot := ⟨.g,13⟩
private def win : Slot := ⟨.f,636⟩
private def answer : Slot := ⟨.f,1089⟩
private def loc (pc : Nat) : Cursor := ⟨7500,pc⟩

/-- After the sole winning write, helpers may return only into the tail
of this chapter (or another helper with that continuation still pending). -/
private def late (c : Cursor) := c.scene == 7500 && 428 ≤ c.pc
private def helper (c : Cursor) := c.scene == 9600 || c.scene == 9999
private def sealedStack : List Cursor → Prop
  | [] => False
  | c::ks => late c = true ∨ (helper c = true ∧ sealedStack ks)

private def sealedAt (s : State) :=
  ∃ c, s.cursor = some c ∧ sealedStack (c::s.stack)

private def confined (c : Cursor) (op : Op) : Bool :=
  match op with
  | .call sc pc => helper ⟨sc,pc⟩
  | .ret => helper c
  | .jump .. => false
  | .test _ pc | .go pc => helper c || late {c with pc}
  | _ => true

private def legal (sc pc : Nat) (i : Instr) :=
  let c := Cursor.mk sc pc
  (i.op.destination != some win || (c == loc 427 && i.op == .set win (.lit 1))) &&
  (!(late c || helper c) || confined c i.op)

def freshCheck (p : Program) :=
  p.mode.bank == .g && checkProgramAt p legal (fun _ _ _ => true)

variable {p : Program} {s t : State} {c : Cursor} {a : Action}

private theorem title_zero (p : Program) (s : State) (mode : p.mode.bank = .g) :
    (title p s).regs.read win = 0 := by
  have ne : win ≠ p.mode := by intro eq; rw [← eq] at mode; contradiction
  simp only [title,titleUpdate_read_ne ne]
  rw [Store.read,Store.lookupFilter s.regs (·.bank == .g) win]; rfl

private theorem nextStack {ks : List Cursor} (h : sealedStack (c::ks)) :
    sealedStack ({c with pc := c.pc+1}::ks) := by
  simp [sealedStack,late,helper] at h ⊢
  exact h.imp_left fun v => ⟨v.1,by omega⟩

private def Safe (s : State) := sealedAt s ∨ s.regs.read win = 0

private theorem confined_step {op : Op} (mode : p.mode.bank = .g)
    (h : sealedStack (c::s.stack)) (allowed : confined c op = true)
    (move : execute p s c op a = some t) : Safe t := by
  have jump : ∀ pc, (helper c || late {c with pc}) = true →
      sealedStack ({c with pc}::s.stack) := by
    intro pc test
    rw [sealedStack] at h ⊢
    rcases Bool.or_eq_true_iff.mp test with alt | later
    · rcases h with early | sub
      · simp [helper,late] at alt early; omega
      · exact .inr ⟨alt,sub.2⟩
    · exact .inl later
  have exit : Safe (title p s) := .inr (title_zero p s mode)
  revert allowed
  apply execute_cases (motive := fun o _ u => confined c o = true → Safe u) move <;> intros
  all_goals try first | exact exit | exact .inl ⟨_,rfl,nextStack h⟩
  all_goals rename_i ok
  · split
    · exact .inl ⟨_,rfl,nextStack h⟩
    · exact .inl ⟨_,rfl,jump _ ok⟩
  · exact .inl ⟨_,rfl,jump _ ok⟩
  · contradiction
  · left; refine ⟨_,rfl,?_⟩; rw [sealedStack]; exact .inr ⟨ok,nextStack h⟩
  · rw [sealedStack] at h
    rcases h with early | sub
    · simp [confined,helper] at ok; simp [late] at early; omega
    · split
      · exact exit
      · rename_i d ks eq
        exact .inl ⟨d,rfl,eq ▸ sub.2⟩

private theorem preserve (ok : freshCheck p = true) (step : Step p s t) (h : Safe s) : Safe t := by
  obtain ⟨a,move⟩ := step
  obtain ⟨mode,scan⟩ := Bool.and_eq_true_iff.mp ok
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at move
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at move
    split at move <;> cases move
    right
    rw [Store.read,Store.lookupFilter s.regs (·.bank == .g) win]; rfl
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at move
    rename_i i
    have law := checkProgramAt_sound scan (by intros; simp [legal,Op.destination,confined]) f
    simp only [legal,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at law
    rcases h with ⟨d,cur,stack⟩ | zero
    · cases Option.some.inj (cur.symm.trans pos)
      apply confined_step (eq_of_beq mode) stack _ move
      apply law.2.resolve_left
      rw [sealedStack] at stack
      rcases stack with l | ⟨u,_⟩ <;> simp_all
    have exit : Safe (title p s) := .inr (title_zero p s (eq_of_beq mode))
    rcases law.1 with ne | ⟨eq,op⟩
    · revert ne
      apply execute_cases (motive := fun o _ u => o.destination ≠ some win → Safe u) move <;> intros
      all_goals try first | exact exit | exact .inr zero | split <;> first | exact exit | exact .inr zero
      all_goals rename_i ne
      all_goals simp [Op.destination] at ne
      all_goals right; simp [Store.read_write,Ne.symm ne,zero]
    · change c = loc 427 at eq
      subst c
      cases a <;> simp [op,execute] at move
      cases move
      left; refine ⟨_,rfl,?_⟩; rw [sealedStack]; exact .inl rfl

theorem fresh {names : NameMode} (ok : freshCheck p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨7500,416⟩) :
    s.regs.read ⟨.f,636⟩ = 0 := by
  rcases reach.invariant (P := Safe) (fun _ _ => preserve ok) (.inr rfl) with ⟨d,cur,h⟩ | zero
  · simp [pos] at cur
    subst d
    simp [sealedStack,late,helper] at h
  · exact zero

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
    | some (.set k (.lit n)) => k != answer && k != clear && go (pc+1) xs last (if k == win then n else value)
    | _ => false

private theorem play_sound {expected value : Int} {fuel pc : Nat} {xs : Picks} {last : Option Nat}
    (ok : play p expected fuel pc xs last value = true) (pos : s.cursor = some (loc pc))
    (known : ∀ i, last = some i → s.regs.read answer = i) (val : s.regs.read win = value) :
    ∃ t, Plays p s xs t ∧ t.cursor = some (loc 595) ∧ t.regs.read win = expected ∧ t.regs.read clear = s.regs.read clear := by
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
        by simpa [t,Store.read_write,show clear ≠ answer by decide] using keep⟩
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
        by simpa [t,Store.read_write,Ne.symm ok.1.2] using keep⟩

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
  | .set k _ => k != win && k != clear
  | .event _ | .nar _ | .syscom _ => true
  | .call sc j => sc == 9600 && j == 2
  | _ => false

private def span (p : Program) (lo hi : Nat) :=
  (List.range' lo (hi-lo)).all fun j => (p.fetch (loc j)).any (forward j hi ·.op)

private def Same (v s : State) :=
  v.regs.read win = s.regs.read win ∧ v.regs.read clear = s.regs.read clear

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
      first | exact ⟨rfl,rfl⟩ | simp [Same,Store.read_write,Ne.symm row.1,Ne.symm row.2]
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
    ∃ t, Plays p s [] t ∧ Outcome p won t ∧ t.regs.read clear = s.regs.read clear := by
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
    ∃ t, Plays p s (picks i j k) t ∧ t.regs.read ⟨.g,13⟩ = s.regs.read ⟨.g,13⟩ ∧
      Outcome p (i.val == 0 && j.val == 0 && k.val == 0) t := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have pass := ok.2 i i.isLt j j.isLt k k.isLt
  obtain ⟨u,path,cur,val,prev⟩ := play_sound pass pos (by simp) (fresh ok.1.1 reach pos)
  obtain ⟨v,tail,out,keep⟩ := finish ok.1.2 cur val
  exact ⟨v,append path tail,keep.trans prev,out⟩

end Clannad.Verify.Quiz
