import Clannad.GlobalInvariants

namespace Clannad.PromptAnchor

/-- An uninterrupted segment, recording every numbered message and every
intervening answer. Calls may use the stack above the arbitrary caller. -/
inductive Segment (p : Program) : State → List (Cursor × Nat) → List (Cursor × Nat) → State → Prop
  | stop (s) : Segment p s [] [] s
  | auto {s u t c i ns xs} : s.cursor = some c → p.fetch c = some i →
      transition p s .advance = some u → Segment p u ns xs t →
      Segment p s (match i.op with | .nar (some n) => (c,n)::ns | _ => ns) xs t
  | answer {s u t c n ns xs} : s.cursor = some c → transition p s (.choose n) = some u →
      Segment p u ns xs t → Segment p s ns ((c,n)::xs) t

/-- A path condition in execution order. Tests see the effect of earlier
assignments, including the parent's menu answer for nested prompts. -/
inductive Requirement where
  | test (e : Expr) (taken : Bool)
  | write (k : Slot) (e : Expr)

abbrev Plan := List Requirement

def accepts (r : Store) : Plan → Bool
  | [] => true
  | .test e b :: rest => ((e.eval r != 0) == b) && accepts r rest
  | .write k e :: rest => accepts (r.write k (e.eval r)) rest

abbrev Scope := Option (Expr × Bool)
abbrev Answers := List (Cursor × Nat)

private def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

private def emit (s : Requirement) (rest : Option Plan) := rest.map (s :: ·)

/-- Stop at the requested menu. No numbered narration can be consumed
unless its serial is the next one requested. Unknown caller returns,
dialogs and unlisted choices reject the path. Fuel only bounds search. -/
def plan (p : Program) (goal : Cursor) (scope : Scope) :
    Nat → Cursor → List Cursor → List Nat → Answers → Option Plan
  | 0, _, _, _, _ => none
  | fuel+1, c, stack, ns, xs =>
    let go := plan p goal scope fuel
    let more := go (next c) stack
    match (p.fetch c).map Instr.op with
    | some (.menu k os) =>
      if c == goal then
        if ns.isEmpty && xs.isEmpty then some (scope.toList.map fun (e,b) => .test e b) else none
      else match xs with
        | (atMenu,n)::rest => if atMenu == c && n < os.size then
            emit (.write k (.lit n)) (more ns rest) else none
        | [] => none
    | some (.nar (some n)) =>
      match ns with
      | m::rest => if n == m then more rest xs else none
      | [] => none
    | some (.nar none) | some (.event _) | some (.syscom _) => more ns xs
    | some (.set k e) => emit (.write k e) (more ns xs)
    | some (.test e j) =>
      emit (.test e true) (more ns xs) <|>
        emit (.test e false) (go ⟨c.scene,j⟩ stack ns xs)
    | some (.go j) => go ⟨c.scene,j⟩ stack ns xs
    | some (.jump sc j) => go ⟨sc,j⟩ stack ns xs
    | some (.call sc j) => go ⟨sc,j⟩ (next c::stack) ns xs
    | some .ret => match stack with
      | [] => none
      | d::ds => go d ds ns xs
    | _ => none

variable {p : Program} {s : State} {c goal : Cursor} {ns : List Nat} {xs : Answers}
  {scope : Scope} {fuel : Nat} {stack : List Cursor} {path : Plan}

def Arrives (p : Program) (s : State) (ns : List Nat) (xs : Answers) (goal : Cursor) (scope : Scope) :=
  ∃ t msgs, Segment p s msgs xs t ∧ msgs.map Prod.snd = ns ∧ t.cursor = some goal ∧
    (∃ k os, (p.fetch goal).map Instr.op = some (.menu k os)) ∧
    scope.all (fun (e,b) => (e.eval t.regs != 0) == b) = true

private theorem auto {u : State} {i : Instr} (pos : s.cursor = some c) (get : p.fetch c = some i)
    (step : execute p s c i.op .advance = some u) (tail : Arrives p u ns xs goal scope) :
    Arrives p s (match i.op with | .nar (some n) => n::ns | _ => ns) xs goal scope := by
  obtain ⟨t,ms,h,rfl,a⟩ := tail
  refine ⟨t,_,.auto pos get (by simpa [transition,pos,get] using step) h,?_,a⟩
  cases i.op <;> try rfl
  rename_i n
  cases n <;> rfl

private theorem emitted {x : Requirement} {rest : Option Plan}
    (h : emit x rest = some path) : ∃ tail, rest = some tail ∧ path = x :: tail := by
  cases rest <;> simp [emit] at h
  exact ⟨_,rfl,h.symm⟩

theorem plan_sound (ok : plan p goal scope fuel c stack ns xs = some path)
    (pos : s.cursor = some c) (st : ∃ base, s.stack = stack ++ base)
    (sat : accepts s.regs path) : Arrives p s ns xs goal scope := by
  induction fuel generalizing s c stack ns xs path with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨base,stk⟩ := st
    cases get : p.fetch c with
    | none => simp [plan,get] at ok
    | some i =>
      obtain ⟨line,op⟩ := i
      cases op <;> simp [plan,get] at ok
      case menu k os =>
        split at ok
        · rename_i eq
          split at ok <;> try contradiction
          rename_i h
          obtain ⟨rfl,rfl⟩ := h
          cases ok
          subst goal
          refine ⟨s,[],.stop _,rfl,pos,⟨k,os,by simp [get]⟩,?_⟩
          cases scope with
          | none => simp
          | some pair => simpa [accepts] using sat
        · split at ok <;> try contradiction
          split at ok <;> try contradiction
          rename_i m n rest h
          obtain ⟨rfl,lt⟩ := h
          obtain ⟨tail,yes,rfl⟩ := emitted ok
          let u := {s with cursor := some (next m), regs := s.regs.write k n}
          obtain ⟨t,ms,seg,more⟩ := ih (s := u) yes rfl ⟨base,stk⟩ sat
          exact ⟨t,ms,.answer pos (by simp [transition,pos,get,execute,guard,lt,u,next]) seg,more⟩
      case test e j =>
        cases h : emit (.test e true) (plan p goal scope fuel (next c) stack ns xs) with
        | some v =>
          rw [h] at ok
          cases ok
          obtain ⟨tail,yes,rfl⟩ := emitted h
          simp [accepts] at sat
          exact auto pos get (by simp [execute,sat.1]; rfl)
            (ih (s := {s with cursor := some (next c)}) yes rfl ⟨base,stk⟩ sat.2)
        | none =>
          rw [h] at ok
          obtain ⟨tail,yes,rfl⟩ := emitted (show emit (.test e false)
            (plan p goal scope fuel ⟨c.scene,j⟩ stack ns xs) = some path from ok)
          simp [accepts] at sat
          exact auto pos get (by simp [execute,sat.1])
            (ih (s := {s with cursor := some ⟨c.scene,j⟩}) yes rfl ⟨base,stk⟩ sat.2)
      case nar n =>
        cases n <;> simp at ok
        · exact auto pos get rfl (ih ok rfl ⟨base,stk⟩ sat)
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        rename_i eq
        subst_vars
        exact auto pos get rfl (ih ok rfl ⟨base,stk⟩ sat)
      case ret =>
        split at ok <;> try contradiction
        rename_i d ds
        exact auto pos get (by simp [execute,stk])
          (ih (s := {s with cursor := some d,stack := ds ++ base}) ok rfl ⟨base,rfl⟩ sat)
      case call => exact auto pos get rfl (ih ok rfl ⟨base,by simp [next,stk]⟩ sat)
      case set =>
        obtain ⟨tail,yes,rfl⟩ := emitted ok
        exact auto pos get rfl (ih yes rfl ⟨base,stk⟩ sat)
      all_goals exact auto pos get rfl (ih ok rfl ⟨base,stk⟩ sat)

-- Try the comparison constants and binary values. This search is not
-- trusted: the complete guard must accept an actual initial store.
private def values : Expr → List (Slot × Int)
  | .bin _ (.read k) (.lit n) => [(k,n),(k,1)]
  | .bin _ l r => values l ++ values r
  | .read k => [(k,1)]
  | .lit _ => []

private def inhabitedPath (path : Plan) :=
  let choices := (path.flatMap fun
    | .test e _ => values e
    | .write .. => []).eraseDups
  let rec search (r : Store) : List Slot → Bool
    | [] => accepts r path
    | k::ks => search r ks || choices.any fun (j,v) =>
        j == k && v != 0 && search ((k,v)::r) ks
  let keys := (choices.map Prod.fst).eraseDups
  keys.length ≤ 12 && search [] keys

private theorem witness (ok : inhabitedPath path) : ∃ r, accepts r path = true := by
  have aux (keys : List Slot) (r : Store) (choices : List (Slot × Int))
      (h : inhabitedPath.search path choices r keys) : ∃ r, accepts r path = true := by
    induction keys generalizing r with
    | nil => exact ⟨r,h⟩
    | cons k ks ih =>
      rw [inhabitedPath.search,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih _ h
      obtain ⟨_,_,hit⟩ := List.any_eq_true.mp h
      exact ih _ (Bool.and_eq_true_iff.mp hit).2
  exact aux _ _ _ (Bool.and_eq_true_iff.mp ok).2

/-- A short local segment, with exactly one permitted input only for
the two second-level room selectors below the same parent prompt. -/
def answers (goal : Cursor) : Answers :=
  match goal.scene,goal.pc with
  | 6428,251 => [(⟨6428,249⟩,0)]
  | 6428,903 => [(⟨6428,249⟩,1)]
  | _,_ => []

def check (p : Program) (c goal : Cursor) (serial : Nat) (silence : Option Nat) (scope : Scope) :=
  (p.fetch c).map Instr.op == some (.nar (some serial)) &&
    (plan p goal scope 12 c [] (serial :: silence.toList) (answers goal)).any inhabitedPath

theorem check_sound {serial : Nat} {silence : Option Nat}
    (ok : check p c goal serial silence scope) :
    (p.fetch c).map Instr.op = some (.nar (some serial)) ∧
    ∃ path, plan p goal scope 12 c [] (serial :: silence.toList) (answers goal) = some path ∧
      (∃ r, accepts r path = true) ∧
      ∀ s : State, s.cursor = some c → accepts s.regs path →
        Arrives p s (serial :: silence.toList) (answers goal) goal scope := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  cases h : plan p goal scope 12 c [] (serial :: silence.toList) (answers goal) with
  | none => simp [h] at ok
  | some path =>
    exact ⟨path,rfl,witness (by simpa [h] using ok.2),fun s pos => plan_sound h pos ⟨s.stack,rfl⟩⟩

/-- Straight approach intervals also admit a reverse check. Every interior
cursor, including the menu, must be entered by fallthrough. One program
scan checks all such intervals together, including saved return addresses. -/
abbrev Fence := Std.HashSet Cursor

private def clear (f : Fence) (c : Cursor) : Op → Bool
  | .go j | .test _ j => decide (⟨c.scene,j⟩ ∉ f)
  | .jump sc j => decide (⟨sc,j⟩ ∉ f)
  | .call sc j => decide (⟨sc,j⟩ ∉ f) && decide (next c ∉ f)
  | _ => true

def checkFence (p : Program) (f : Fence) :=
  p.entries.all (fun e => decide (⟨e.scene,0⟩ ∉ f)) &&
    GlobalInvariants.checkProgramAt p (fun sc j i => clear f ⟨sc,j⟩ i.op) (fun _ _ _ => true)

variable {f : Fence} {t : State} {a : Action}

private def Clean (f : Fence) (s : State) := ∀ x ∈ s.stack, x ∉ f

private theorem step (ok : checkFence p f) (clean : Clean f s)
    (tr : transition p s a = some t) :
    Clean f t ∧ ∀ d ∈ f, t.cursor = some d → s.cursor.map next = some d := by
  obtain ⟨entries,scan⟩ := Bool.and_eq_true_iff.mp ok
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle,guard] at tr
    rename_i idx
    cases h : p.entries[idx]? <;> simp [h] at tr
    split at tr <;> simp [failure] at tr
    subst t
    simp [Clean]
    rintro d inside rfl
    exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp entries _ (Array.mem_of_getElem? h)) inside
  | some c =>
    cases get : p.fetch c with
    | none => simp [transition,pos,get] at tr
    | some i =>
      have allowed := GlobalInvariants.checkProgramAt_sound scan
        (by intros; rfl) get
      have ex : execute p s c i.op a = some t := by simpa [transition,pos,get] using tr
      revert allowed
      apply execute_cases (motive := fun o _ u => clear f c o = true →
        Clean f u ∧ ∀ d ∈ f, u.cursor = some d → some (next c) = some d) ex
      all_goals intros; rename_i h; simp [Clean,clear,next,title] at h ⊢
      all_goals try exact clean
      all_goals try exact ⟨clean,by rintro d inside rfl; contradiction⟩
      case test => split <;> simp; exact ⟨clean,by rintro d inside rfl; contradiction⟩; exact clean
      case call => exact ⟨⟨h.2,clean⟩,by rintro d inside rfl; exact False.elim (h.1 inside)⟩
      case ret =>
        unfold Clean at clean
        cases hst : s.stack <;> simp [hst,title] at clean ⊢
        exact ⟨clean.2,by rintro d inside rfl; exact False.elim (clean.1 inside)⟩

/-- Full VM history, newest predecessor first, including interrupts and entries. -/
inductive History (p : Program) : State → List (Option Cursor) → Prop
  | title (s : State) : s.cursor = none → s.stack = [] → History p s []
  | snoc {s t a xs} : History p s xs → transition p s a = some t → History p t (s.cursor::xs)

private theorem cleanStack {history} (ok : checkFence p f) (run : History p s history) : Clean f s := by
  induction run with
  | title _ _ stk => simp [Clean,stk]
  | snoc _ tr ih => exact (step ok ih tr).1

def chain (c : Cursor) : Nat → List (Option Cursor)
  | 0 => []
  | n+1 => some {c with pc := c.pc+n} :: chain c n

/-- Every arrival at the end of a protected interval has the whole
declared approach as an immediate suffix, irrespective of binding scope. -/
theorem reverse_sound {history} (ok : checkFence p f) (run : History p s history)
    (n : Nat) (guarded : ∀ j < n, {c with pc := c.pc+j+1} ∈ f)
    (atEnd : s.cursor = some {c with pc := c.pc+n}) :
    (chain c n).IsPrefix history := by
  induction n generalizing s history with
  | zero => simp [chain]
  | succ n ih =>
    cases run with
    | title _ idle => simp [idle] at atEnd
    | @snoc u _ _ prev prior tr =>
      have hit := (step ok (cleanStack ok prior) tr).2 _ (guarded n (by omega)) atEnd
      have pos : u.cursor = some {c with pc := c.pc+n} := by
        cases loc : u.cursor with
        | none => simp [loc] at hit
        | some d => cases d; simpa [loc,next,Cursor.mk.injEq] using hit
      obtain ⟨rest,rfl⟩ := ih prior (fun j h => guarded j (by omega)) pos
      exact ⟨rest,by simp [chain,pos]⟩

/-- Protect contiguous approaches only. The search-room returns and
other merging paths have independent forward certificates. The menu at
1427:190 also accepts a jump after the previous prompt's first option. -/
def protect (p : Program) (f : Fence) (c goal : Cursor) : Fence :=
  let n := goal.pc - c.pc
  if c.scene == goal.scene && n ≤ 12 && goal != ⟨1427,190⟩ &&
      (List.range n).all (fun j => match (p.fetch {c with pc := c.pc+j}).map Instr.op with
        | some (.nar _) | some (.test ..) | some (.set ..) | some (.event _) | some (.syscom _) => true
        | _ => false) then
    (List.range n).foldl (fun acc j => acc.insert {c with pc := c.pc+j+1}) f
  else f

end Clannad.PromptAnchor
