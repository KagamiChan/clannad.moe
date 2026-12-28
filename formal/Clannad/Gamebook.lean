import Clannad.GlobalInvariants
import Clannad.Verify.EventNecessity

namespace Clannad.Gamebook

abbrev g := Slot.mk .g
abbrev scratch : Slot := ⟨.f,1089⟩
abbrev site := Cursor.mk 555
def loc (s : State) (pc : Nat) := {s with cursor := some (site pc)}
def pick (s : State) (i : Nat) := {s with regs := s.regs.write scratch i}
def word : List Nat := [1,1,0,0,0,1,0,1,1]

def award (s : State) :=
  if s.regs.read (g 120) = 0 then
    {s with regs := (s.regs.write (g 120) 1).write (g 123) (s.regs.read (g 123) + 1)}
  else s

def platinum (s : State) :=
  if s.regs.read (g 123) = 21 then {s with regs := s.regs.write (g 102) 1} else s

def grant (s : State) := platinum (award s)

variable {p : Program} {s t u : State}

/-- No alternative action, including an interrupt, is possible. -/
inductive Forced (p : Program) : State → State → Prop where
  | done (s) : Forced p s s
  | step {s t u} (edge : ∀ a, transition p s a = if a = .advance then some t else none)
      (rest : Forced p t u) : Forced p s u

theorem Forced.trans (h : Forced p s t) (k : Forced p t u) : Forced p s u := by
  induction h with
  | done => exact k
  | step e _ ih => exact .step e (ih k)

private def test (r : Slot) (v j : Nat) := Op.test (.bin .eq (.read r) (.lit v)) j
private def put (i : Nat) := Op.set (g i) (.lit 1)
private def inc := Op.set (g 123) (.bin .add (.read (g 123)) (.lit 1))
private def ops : List (Nat × Op) := [
  (135,test (g 120) 0 138),(136,put 120),(137,inc),(138,test (g 123) 21 140),
  (139,put 102),(145,.ret),(147,test scratch 0 149),(148,.go 0),
  (149,test scratch 1 153),(150,.event (.background 717902211)),(152,.ret)]

def fixed (p : Program) := ops.all fun (pc,o) => (p.fetch (site pc)).map Instr.op == some o

private theorem hop {pc o} (ok : fixed p) (mem : (pc,o) ∈ ops)
    (edge : ∀ a, execute p (loc s pc) (site pc) o a = if a = .advance then some t else none) :
    Forced p (loc s pc) t := by
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp (eq_of_beq (List.all_eq_true.mp ok _ mem))
  exact .step (by simpa [transition,loc,f,e] using edge) (.done _)

private theorem branch (ok : fixed p) (s : State) (pc : Nat) (k : Slot) (v j : Nat)
    (mem : (pc,test k v j) ∈ ops := by decide) :
    Forced p (loc s pc) (loc s (if s.regs.read k = v then pc+1 else j)) :=
  hop ok mem (by intro a; cases a <;> simp [execute,test,Expr.eval,truth,loc,site] <;> split <;> simp_all)

theorem atomic (ok : fixed p) (s : State) : Forced p (loc s 135) (loc (grant s) 140) := by
  have first : Forced p (loc s 135) (loc (award s) 138) := by
    have h := branch ok s 135 (g 120) 0 138
    by_cases z : s.regs.read (g 120) = 0 <;> simp [award,z] at h ⊢
    · exact h.trans ((hop (s := s) (pc := 136) (o := put 120)
        (t := loc {s with regs := s.regs.write (g 120) 1} 137) ok (by decide)
        (by intro a; cases a <;> rfl)).trans
        (hop (pc := 137) (o := inc) ok (by decide)
          (by intro a; cases a <;> simp [execute,inc,Expr.eval,loc,site,g,Store.read_write])))
    · exact h
  refine first.trans ?_
  have h := branch ok (award s) 138 (g 123) 21 140
  by_cases z : (award s).regs.read (g 123) = 21 <;> simp [grant,platinum,z] at h ⊢
  · exact h.trans (hop (pc := 139) (o := put 102) ok (by decide) (by intro a; cases a <;> rfl))
  · exact h

/-- The only round-local register is the last menu answer. -/
def Frame (s t : State) :=
  t.stack = s.stack ∧ t.syscomEnabled = s.syscomEnabled ∧ t.names = s.names ∧
    ∀ k ≠ scratch, t.regs.read k = s.regs.read k

theorem Frame.pickAnswer (fr : Frame s t) (i : Nat) : Frame s (pick t i) :=
  ⟨fr.1,fr.2.1,fr.2.2.1,fun k ne => by simp [pick,Store.read_write,ne,fr.2.2.2 k ne]⟩

/-- Exact effect even for imported nonbinary flags. Only zero earns credit. -/
def Credit (s t : State) :=
  let old := s.regs.read (g 120)
  let count := s.regs.read (g 123)
  let total := t.regs.read (g 123)
  t.regs.read (g 120) = (if old = 0 then 1 else old) ∧
  total = count + (if old = 0 then 1 else 0) ∧ total ≤ count + 1 ∧
  (total = count + 1 ↔ old = 0) ∧
  t.regs.read (g 102) = (if total = 21 then 1 else s.regs.read (g 102))

theorem credit (fr : Frame s t) : Credit s (grant t) := by
  have a := fr.2.2.2 (g 120) (by decide)
  have b := fr.2.2.2 (g 123) (by decide)
  have c := fr.2.2.2 (g 102) (by decide)
  unfold grant platinum award
  split <;> split <;> simp [Credit,Store.read_write,g] at * <;> (repeat' first | omega | split)

theorem reachable_credit {names} (reach : Reachable Generated.program {names} s) (fr : Frame s t) :
    (grant t).regs.read (g 120) = 1 ∧
    (grant t).regs.read (g 123) = s.regs.read (g 123) + (1 - s.regs.read (g 120)) := by
  obtain ⟨a,b,_⟩ := credit fr
  rcases GlobalInvariants.progress_binary reach (r := g 120) (by decide) with h|h <;>
    simp [h] at a b ⊢ <;> exact ⟨a,b⟩

def Exit (p : Program) (s : State) :=
  ∀ i, g i ≠ p.mode → (title p s).regs.read (g i) = s.regs.read (g i)

private theorem redraw (p : Program) (s : State) : Exit p s :=
  fun i ne => by simp [title,GlobalInvariants.titleUpdate_read_ne ne,Store.read_persistent,g]

def interrupt (p : Program) (s : State) (window : Bool) (a : Action) :=
  if a == .interrupt && window && s.syscomEnabled then some (title p s) else none

def Auto (p : Program) (s t : State) (window : Bool) :=
  Exit p s ∧ ∀ a, transition p s a = if a = .advance then some t else interrupt p s window a

def Menu (p : Program) (s : State) (pc n : Nat) :=
  Exit p (loc s pc) ∧ ∀ a, transition p (loc s pc) a = match a with
    | .choose i => if i < n then some (loc (pick s i) (pc+1)) else none
    | _ => interrupt p (loc s pc) true a

private theorem menu_sound {pc n} (s : State)
    (ok : (match (p.fetch (site pc)).map Instr.op with
      | some (.menu k os) => k == scratch && os.size == n
      | _ => false) = true) : Menu p s pc n := by
  split at ok <;> simp at ok
  rename_i k os h
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp h
  refine ⟨redraw _ _,fun a => ?_⟩
  cases a <;> cases on : s.syscomEnabled <;>
    simp [transition,loc,f,e,ok,execute,guard,interrupt,on,pick,title,site] <;>
    split <;> rfl

def back (s : State) := {s with cursor := s.stack.head?, stack := s.stack.tail}

/-- After the last effect every remaining narration offers exactly the
same title observation. The return itself cannot be interrupted. -/
def Return (p : Program) (s : State) (start stop : Nat) :=
  (∀ pc ∈ List.range' start (stop-start), Auto p (loc s pc) (loc s (pc+1)) true) ∧
  Forced p (loc s stop) (back s)

private def windows (p : Program) (start stop : Nat) :=
  (List.range' start (stop-start)).all fun pc =>
    match (p.fetch (site pc)).map Instr.op with
    | some (.nar _) => true
    | _ => false

private theorem narration {a b} (win : windows p a b) (s : State)
    (pc : Nat) (h : pc ∈ List.range' a (b-a)) :
    Auto p (loc s pc) (loc s (pc+1)) true := by
  have pass := List.all_eq_true.mp win pc h
  split at pass <;> try contradiction
  rename_i _ hit
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp hit
  refine ⟨redraw _ _,fun act => ?_⟩
  cases act <;> cases on : s.syscomEnabled <;>
    simp [transition,loc,f,e,execute,guard,interrupt,on,site]

private theorem returns {a b} (ok : fixed p) (win : windows p a b)
    (mem : (b,.ret) ∈ ops) (stack : s.stack ≠ []) : Return p s a b := by
  constructor
  · exact narration win s
  · apply hop ok mem
    intro act
    cases st : s.stack <;> simp [st] at stack
    cases act <;> simp [execute,loc,back,st]

/-- A finite, exhaustive VM tree. Every internal vertex carries the
original frame, including at interruptible prefixes. Only the retry arm
hands control to the continuation, with the answer history reset. -/
inductive Round (p : Program) (root : State) (again : State → Prop) :
    List Nat → State → Prop where
  | auto {s w pc j window} (before : pc < 135) (frame : Frame root s)
      (edge : Auto p (loc s pc) (loc s j) window)
      (next : Round p root again w (loc s j)) : Round p root again w (loc s pc)
  | ask {s w pc n} (before : pc < 135) (frame : Frame root s)
      (edge : Menu p s pc n) (arity : 2 ≤ n) (more : w ≠ word)
      (all : ∀ i < n, Round p root again (w ++ [i]) (loc (pick s i) (pc+1))) :
      Round p root again w (loc s pc)
  | win {s} (frame : Frame root s)
      (block : Forced p (loc s 135) (loc (grant s) 140))
      (effect : Credit root (grant s)) (finish : Return p (grant s) 140 145) :
      Round p root again word (loc s 135)
  | loss {s w} (miss : ¬ w <+: word) (frame : Frame root s)
      (edge : Menu p s 146 2)
      (retry : Forced p (loc (pick s 0) 147) (loc (pick s 0) 0))
      (keep : Frame root (loc (pick s 0) 0)) (next : again (loc (pick s 0) 0))
      (leave : Forced p (loc (pick s 1) 147) (loc (pick s 1) 151))
      (finish : Return p (pick s 1) 151 152) :
      Round p root again w (loc s 146)

private def retryMenu (p : Program) :=
  match (p.fetch (site 146)).map Instr.op with
  | some (.menu k os) => k == scratch && os.size == 2
  | _ => false

private def tails (p : Program) :=
  fixed p && windows p 140 145 && windows p 151 152 && retryMenu p

private theorem restart (ok : fixed p) (s : State) :
    Forced p (loc (pick s 0) 147) (loc (pick s 0) 0) := by
  have h := branch ok (pick s 0) 147 scratch 0 149
  simp [pick,Store.read_write] at h
  exact h.trans (hop (pc := 148) (o := .go 0) ok (by decide) (by intro a; cases a <;> rfl))

private theorem abandon (ok : fixed p) (s : State) :
    Forced p (loc (pick s 1) 147) (loc (pick s 1) 151) := by
  have h := branch ok (pick s 1) 147 scratch 0 149
  have j := branch ok (pick s 1) 149 scratch 1 153
  simp [pick,Store.read_write] at h j
  exact h.trans (j.trans (hop (pc := 150) (o := .event (.background 717902211))
    ok (by decide) (by intro a; cases a <;> rfl)))

open Verify.EventNecessity (eval eval_sound)

private def visit (rec : Nat → Store → List Nat → Bool) (pc : Nat) (r : Store) (w : List Nat) :
    Op → Bool
  | .nar _ | .event _ => rec (pc+1) r w
  | .go j => rec j r w
  | .test e j => (eval r.lookup e).any fun v => rec (if v != 0 then pc+1 else j) r w
  | .menu k os => k == scratch && 2 ≤ os.size && w != word &&
    (List.range os.size).all fun i => rec (pc+1) [(scratch,i)] (w ++ [i])
  | _ => false

/-- Fuel bounds one acyclic decision tree only. No retry is unfolded. -/
private def walk (p : Program) : Nat → Nat → Store → List Nat → Bool
  | 0, _, _, _ => false
  | n+1, pc, r, w =>
    if pc = 135 then w == word
    else if pc = 146 then decide (¬ w <+: word)
    else pc < 135 && (p.fetch (site pc)).any fun i => visit (walk p n) pc r w i.op

def check (p : Program) :=
  (p.mode == g 1007 && windows p 134 135 &&
    (p.fetch ⟨420,126⟩).map Instr.op == some (.call 555 0)) && tails p && walk p 136 0 [] []

/-- The last narration before the grant still allows leaving without credit.
Title promotions touch only the title mode, including on post-grant exits. -/
theorem interruption (ok : check p) (s : State) :
    Auto p (loc s 134) (loc s 135) true ∧
    ∀ i : Nat, i ≠ 1007 → (title p s).regs.read (g i) = s.regs.read (g i) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨mode,nar⟩,_⟩,_⟩,_⟩ := ok
  constructor
  · exact narration nar s 134 (by decide)
  · exact fun i ne => redraw p s i (by simp [mode,g,ne])

private theorem walk_sound {root : State} {again : State → Prop} {n pc r w}
    (ok : tails p) (stack : root.stack ≠ [])
    (resume : ∀ t, Frame root t → t.cursor = some (site 0) → again t)
    (pass : walk p n pc r w) (fr : Frame root s)
    (known : ∀ k v, r.lookup k = some v → s.regs.read k = v) :
    Round p root again w (loc s pc) := by
  induction n generalizing s pc r w with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at pass
    have nonempty : s.stack ≠ [] := fr.1 ▸ stack
    have parts := ok
    simp only [tails,Bool.and_eq_true] at parts
    obtain ⟨⟨⟨fix,win⟩,lose⟩,menu⟩ := parts
    split at pass
    · subst pc
      obtain rfl := eq_of_beq pass
      exact .win fr (atomic fix _) (credit fr) (returns fix win (by decide)
        (by unfold grant platinum award; split <;> split <;> exact nonempty))
    split at pass
    · subst pc
      simp at pass
      exact .loss pass fr (menu_sound s menu) (restart fix _) (fr.pickAnswer 0)
        (resume _ (show Frame root (loc (pick s 0) 0) from fr.pickAnswer 0) rfl)
        (abandon fix _) (returns fix lose (by decide) nonempty)
    obtain ⟨lt,pass⟩ := Bool.and_eq_true_iff.mp pass
    have before := of_decide_eq_true lt
    cases f : p.fetch (site pc) <;> simp only [f,Option.any_none,Option.any_some] at pass
    · contradiction
    rename_i ins
    cases op : ins.op <;> simp [op,visit] at pass
    case menu k os =>
      obtain ⟨⟨⟨rfl,arity⟩,more⟩,all⟩ := pass
      refine .ask before fr (menu_sound s (by simp [f,op])) arity more ?_
      intro i hi
      refine ih (all i hi) (fr.pickAnswer i) ?_
      intro k v h
      by_cases eq : k = scratch <;>
        simp [List.lookup_cons,eq,beq_false_of_ne,pick,Store.read_write] at h ⊢
      exact h
    case test e j =>
      cases value : eval r.lookup e <;> simp [value] at pass
      have eq := eval_sound known value
      refine .auto (window := false) before fr ⟨redraw _ _,?_⟩ (ih pass fr known)
      intro a
      cases a <;> simp [transition,loc,f,op,execute,interrupt,eq,site] <;> split <;> simp_all
    case nar =>
      refine .auto (window := true) before fr ⟨redraw _ _,?_⟩ (ih pass fr known)
      intro a
      cases a <;> cases on : s.syscomEnabled <;>
        simp [transition,loc,f,op,execute,interrupt,guard,on,site]
    all_goals
      refine .auto (window := false) before fr ⟨redraw _ _,?_⟩ (ih pass fr known)
      intro a
      cases a <;> simp [transition,loc,f,op,execute,interrupt,site]

/-- Depth counts completed retries before the last covered round. At
depth zero even a further retry still has to restore the original frame. -/
def Rounds (p : Program) (root : State) : Nat → State → Prop
  | 0 => Round p root (fun _ => True) []
  | n+1 => Round p root (Rounds p root n) []

theorem closure (ok : check p) (stack : s.stack ≠ []) (n : Nat) :
    Rounds p s n (loc s 0) := by
  simp only [check,Bool.and_eq_true] at ok
  have all (m : Nat) (t : State) (fr : Frame s t) (pos : t.cursor = some (site 0)) :
      Rounds p s m t := by
    have same : loc t 0 = t := by simp [loc,← pos]
    induction m generalizing t with
    | zero =>
      rw [← same,Rounds]
      exact walk_sound ok.1.2 stack (fun _ _ _ => trivial) ok.2 fr (by simp)
    | succ m ih =>
      rw [← same,Rounds]
      exact walk_sound ok.1.2 stack (fun u f h => ih u f h (by simp [loc,← h])) ok.2 fr (by simp)
  exact all n _ ⟨rfl,rfl,rfl,fun _ _ => rfl⟩ rfl

theorem call (ok : check p) (pos : s.cursor = some ⟨420,126⟩)
    (n : Nat) :
    ∃ t, transition p s .advance = some t ∧ t.stack = ⟨420,127⟩ :: s.stack ∧ Rounds p t n t := by
  have entry := ok
  simp only [check,Bool.and_eq_true,beq_iff_eq] at entry
  obtain ⟨i,f,e⟩ := Option.map_eq_some.mp entry.1.1.2
  exact ⟨loc {s with stack := ⟨420,127⟩ :: s.stack} 0,
    by simp [transition,pos,f,e,execute,loc,site],rfl,closure ok (by simp [loc]) n⟩

/-- A visible answer word includes the forced advances up to the first
grant test. An interrupt before that test ends the play early, even if
the last menu has already been answered. -/
inductive Wins (p : Program) : State → List Nat → Prop where
  | hit {s} : s.cursor = some (site 135) → Wins p s []
  | auto {s t pc xs} : s.cursor = some (site pc) → pc < 135 →
      transition p s .advance = some t → Wins p t xs → Wins p s xs
  | answer {s t pc i xs} : s.cursor = some (site pc) → pc < 135 →
      transition p s (.choose i) = some t → Wins p t xs → Wins p s (i::xs)

theorem winning_iff {root again w} (tree : Round p root again w s) (xs : List Nat) :
    Wins p s xs ↔ w ++ xs = word := by
  induction tree generalizing xs with
  | auto before _ edge _ ih =>
    constructor
    · intro run
      cases run with
      | hit h => simp [loc,site] at h; omega
      | auto _ _ step rest =>
        rw [edge.2] at step
        simp at step
        subst_vars
        exact (ih _).mp rest
      | answer _ _ step _ => simp [edge.2,interrupt] at step
    · exact fun h => .auto rfl before (by simp [edge.2]) ((ih _).mpr h)
  | @ask s w pc n before _ edge arity more _ ih =>
    constructor
    · intro run
      cases run with
      | hit h => simp [loc,site] at h; omega
      | auto _ _ step _ => simp [edge.2,interrupt] at step
      | answer _ _ step rest =>
        rw [edge.2] at step
        dsimp only at step
        split at step <;> simp at step
        rename_i lt
        subst_vars
        simpa using (ih _ lt _).mp rest
    · intro h
      cases xs with
      | nil => exact False.elim (more (by simpa using h))
      | cons i xs =>
        have mem : i ∈ word := h ▸ List.mem_append_right w (List.mem_cons_self _ _)
        have lt : i < n := by simp [word] at mem; omega
        exact .answer rfl before (by simp [edge.2,lt]) ((ih i lt xs).mpr (by simpa using h))
  | win =>
    constructor
    · intro run
      cases run <;> simp_all [loc,site]
    · intro h
      have : xs = [] := by simpa using h
      subst xs
      exact .hit rfl
  | loss miss =>
    constructor
    · intro run
      cases run <;> simp_all [loc,site] <;> omega
    · exact fun h => False.elim (miss ⟨xs,h⟩)

end Clannad.Gamebook
