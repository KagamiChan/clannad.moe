import Clannad.GlobalInvariants
import Clannad.Verify.BadgeClaims
import Clannad.ReadFlow

namespace Clannad.Verify

private def occurs (base regs : Store) (pos : Cursor) (line : Nat) : EventEffect → Bool
  | .increment n => regs.read ⟨.f,n⟩ == base.read ⟨.f,n⟩ + 1
  | .visit scene target => pos.scene == scene && line == target

/-- Observe the first effect before the next input, including the input site
itself for visit effects. An invalid advance or an exhausted budget is unknown. -/
private def observeFrom (p : Program) (effect : EventEffect) (base : Store) :
    Nat → State → Option Bool
  | 0, _ => none
  | fuel+1, s => do
    let some pos := s.cursor | return false
    let instr ← p.fetch pos
    if occurs base s.regs pos instr.line effect then return true
    if instr.op matches .menu .. | .dialog _ then return false
    observeFrom p effect base fuel (← transition p s .advance)

/-- Measure through the first observation, including the final inspection.
The proved observer below still checks each step. A repeated control or
an illegal transition leaves it short of a positive or negative result. -/
private def effectInspections (p : Program) (effect : EventEffect) (base : Store) (start : State) :
    Nat := Id.run do
  let mut s := start
  let mut progress := RunProgress.start s.cursor s.stack
  let mut n := 0
  repeat
    let some pos := s.cursor | return n+1
    let some ins := p.fetch pos | break
    if occurs base s.regs pos ins.line effect || (ins.op matches .menu .. | .dialog _) then return n+1
    let some t := transition p s .advance | break
    let some more := progress.step pos s.stack .advance t.cursor false | break
    progress := more
    s := t
    n := n+1
  return n

def observeEffect (p : Program) (effect : EventEffect) (start : State)
    (answer : Nat) : Option Bool := do
  let s ← transition p start (.choose answer)
  observeFrom p effect start.regs (effectInspections p effect start.regs s) s

namespace ChoiceImpact

/-- Specialize the menu result until the next input. Calls may be followed
into the callee, but returning through an unknown stack gives no proof. -/
private def successors (key : Slot) (answer : Nat) (counter : Option Slot) (c : Cursor)
    (op : Op) : Option (List Cursor) :=
  let next := Cursor.mk c.scene (c.pc+1)
  match op with
  | .test e alt =>
    let other := Cursor.mk c.scene alt
    match ReadFlow.specialize key answer e with
    | .lit v => some [if v != 0 then next else other]
    | _ => some [next,other]
  | .go pc => some [⟨c.scene,pc⟩]
  | .jump sc pc | .call sc pc => some [⟨sc,pc⟩]
  | .nar _ | .event _ | .syscom _ => some [next]
  | .set r _ =>
    if r == key || counter == some r then none else some [next]
  | .dialog _ | .menu .. | .returnmenu => some []
  | .ret | .nameCheck .. => none

private theorem successors_sound {p : Program} {s t : State} {c : Cursor} {op : Op}
    {key : Slot} {counter : Option Slot} {answer : Nat} {ds : List Cursor}
    (val : s.regs.read key = answer)
    (safe : successors key answer counter c op = some ds)
    (step : execute p s c op .advance = some t) (active : t.cursor ≠ none) :
    (∃ d ∈ ds, t.cursor = some d) ∧ t.regs.read key = answer ∧
      counter.map t.regs.read = counter.map s.regs.read := by
  cases op <;> simp only [successors, execute, Option.pure_def, Option.some.injEq] at safe step
  all_goals try contradiction
  all_goals try subst t; subst ds; simp [val, title] at *
  · split at safe <;> try contradiction
    rename_i distinct
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at distinct
    cases step
    cases safe
    cases counter <;> simp_all [Store.read_write, Ne.symm distinct.1]
  rename_i e alt
  have eqn := ReadFlow.specialize_eval val e
  cases spec : ReadFlow.specialize key answer e <;> simp only [spec, Expr.eval] at safe eqn
  all_goals cases safe
  all_goals split at step <;> cases step <;> simp_all

private def watched : EventEffect → Option Slot
  | .increment n => some ⟨.f,n⟩
  | .visit .. => none

private def misses (pos : Cursor) (line : Nat) : EventEffect → Bool
  | .increment _ => true
  | .visit sc target => !(pos.scene == sc && line == target)

private theorem misses_sound {pos : Cursor} {line : Nat} {effect : EventEffect}
    {base regs : Store} (miss : misses pos line effect = true)
    (same : (watched effect).map regs.read = (watched effect).map base.read) :
    occurs base regs pos line effect = false := by
  cases effect <;> simp_all [misses, occurs, watched]
  · omega
  · exact fun eq => miss.resolve_left (fun ne => ne eq)

/-- Budget exhaustion never certifies a path. Bound both path length and
branching so a large unknown subtree cannot turn the precheck into search. -/
private def quiet (p : Program) (key : Slot) (answer : Nat) (effect : EventEffect) :
    Nat → Nat → Cursor → Bool
  | 0, _, _ => false
  | fuel+1, forks, c =>
    (p.fetch c).any fun i => misses c i.line effect &&
      (successors key answer (watched effect) c i.op).any fun ds =>
        let cost := ds.length - 1
        cost ≤ forks && ds.all (quiet p key answer effect fuel (forks - cost))

private theorem quiet_sound {p : Program} {key : Slot} {answer fuel forks : Nat} {effect : EventEffect}
    {c : Cursor} {s : State} {base : Store} {steps : Nat}
    (h : quiet p key answer effect fuel forks c = true)
    (cur : s.cursor = some c) (val : s.regs.read key = answer)
    (same : (watched effect).map s.regs.read = (watched effect).map base.read) :
    observeFrom p effect base steps s ≠ some true := by
  induction fuel generalizing s c steps forks <;> simp only [quiet] at h
  · contradiction
  rename_i fuel ih
  cases fetch : p.fetch c <;>
    simp only [fetch, Option.any_none, Option.any_some, Bool.and_eq_true] at h <;> try contradiction
  rename_i ins
  obtain ⟨miss,h⟩ := h
  cases safe : successors key answer (watched effect) c ins.op <;>
    simp only [safe, Option.any_none, Option.any_some, Bool.and_eq_true] at h <;> try contradiction
  cases steps with
  | zero => simp [observeFrom]
  | succ steps =>
    simp [observeFrom, cur, fetch, misses_sound miss same]
    generalize (match ins.op with | .menu .. | .dialog _ => true | _ => false) = input
    cases input <;> simp
    intro bad
    obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
    have step : execute p s c ins.op .advance = some t := by simpa [transition,cur,fetch] using run
    by_cases active : t.cursor = none
    · cases steps <;> simp [observeFrom,active] at hit
    obtain ⟨⟨d,mem,atD⟩,kept,unchanged⟩ := successors_sound val safe step active
    exact ih (List.all_eq_true.mp h.2 d mem) atD kept (unchanged.trans same) hit

/-- The chosen menu arm cannot produce the requested effect in any
incoming store. A possible overwrite or unknown return gives no proof. -/
def excludesEffect (p : Program) (c : Cursor) (answer : Nat) (effect : EventEffect) : Bool :=
  (p.fetch c).any fun ins => match ins.op with
  | .menu key _ =>
    watched effect != some key && quiet p key answer effect 128 2 ⟨c.scene,c.pc+1⟩
  | _ => false

theorem excludesEffect_sound {p : Program} {c : Cursor} {answer : Nat} {effect : EventEffect}
    (h : excludesEffect p c answer effect = true) {s : State} (cur : s.cursor = some c) :
    observeEffect p effect s answer ≠ some true := by
  cases fetch : p.fetch c <;> simp [excludesEffect, fetch] at h
  split at h <;> try contradiction
  rename_i ins key opts menu
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  intro bad
  obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
  simp [transition,cur,fetch,menu,execute,guard] at run
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp run
  cases eq
  exact quiet_sound h.2 rfl (by simp [Store.read_write])
    (by cases he : watched effect <;> simp_all [Store.read_write]) hit

/-- Follow only returns paired with calls made after the choice. -/
private def frames (c : Cursor) (ks : List Cursor) : Op → List Cursor
  | .call .. => {c with pc := c.pc+1} :: ks
  | .ret => ks.tail
  | _ => ks

private theorem advance {p : Program} {s : State} {c : Cursor} {op : Op}
    {k : Slot} {n : Nat} {counter : Option Slot} {ds ks stack : List Cursor}
    (saved : s.stack = ks ++ stack) (safe : successors k n counter c op = some ds)
    (more : ds ≠ []) :
    ∃ t, execute p s c op .advance = some t ∧ t.cursor ≠ none ∧
      t.stack = frames c ks op ++ stack ∧ t.names = s.names := by
  cases op <;> simp [successors,execute,frames,saved] at safe ⊢
  case test => split <;> simp
  all_goals contradiction

private def onward (k : Slot) (n : Nat) (counter : Option Slot) (c : Cursor)
    (ks : List Cursor) (op : Op) :=
  match op with
  | .ret => ks.head?.map (fun d => [d])
  | .nameCheck r .. => if r == k || counter == some r then none else some [⟨c.scene,c.pc+1⟩]
  | _ => successors k n counter c op

private theorem onward_sound {p : Program} {s : State} {c : Cursor} {op : Op}
    {k : Slot} {n : Nat} {counter : Option Slot} {ds ks stack : List Cursor}
    (valid : validProfile p s.names = true) (saved : s.stack = ks ++ stack) (val : s.regs.read k = n)
    (safe : onward k n counter c ks op = some ds) (more : ds ≠ []) :
    ∃ t, execute p s c op .advance = some t ∧ t.names = s.names ∧ t.stack = frames c ks op ++ stack ∧
      (∃ d ∈ ds, t.cursor = some d) ∧ t.regs.read k = n ∧
      counter.map t.regs.read = counter.map s.regs.read := by
  unfold onward at safe
  split at safe
  · cases ks <;> simp at safe
    subst ds
    simp [execute,saved,frames,val]
  · split at safe <;> try contradiction
    rename_i r i d ne
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ne
    cases safe
    cases hn : s.names <;> simp [validProfile,hn] at valid
    all_goals cases counter <;> simp_all [execute,frames,Store.read_write,Ne.symm ne.1]
  obtain ⟨t,step,on,stk,names⟩ := advance (p := p) saved safe more
  exact ⟨t,step,names,stk,successors_sound val safe step on⟩
/-- Impression is a repeatable counter. The other event prerequisites
are set to one, even if the incoming store already contains a one. -/
private def grant (n : Nat) : Op :=
  let k : Slot := ⟨.f,n⟩
  .set k (if n == impressionCounter then .bin .add (.read k) (.lit 1) else .lit 1)

private def endpoint (c : Cursor) (i : Instr) : EventEffect → Bool
  | .visit sc line => c.scene == sc && i.line == line
  | .increment n => i.op == grant n

def Outcome (p : Program) (base : Store) (t : State) : EventEffect → Prop
  | .visit sc line => ∃ c i, t.cursor = some c ∧ p.fetch c = some i ∧ c.scene = sc ∧ i.line = line
  | .increment n =>
    let k : Slot := ⟨.f,n⟩
    ∃ u, transition p t .advance = some u ∧
      u.regs.read k = (if n == impressionCounter then base.read k + 1 else 1)

private theorem endpoint_sound {p : Program} {s : State} {base : Store} {c : Cursor}
    {i : Instr} {effect : EventEffect} (cur : s.cursor = some c) (fetch : p.fetch c = some i)
    (same : (watched effect).map s.regs.read = (watched effect).map base.read)
    (hit : endpoint c i effect = true) : Outcome p base s effect := by
  cases effect <;> simp [endpoint,Outcome,watched] at hit same ⊢
  · simp [transition,cur,fetch,hit,execute,grant,Store.read_write]
    split <;> simp [Expr.eval,same]
  exact ⟨c,cur,i,fetch,hit⟩

/-- Specialize only the menu answer. Every unresolved branch must reach
the effect before another input or an unknown return. -/
private def forces (p : Program) (k : Slot) (answer : Nat) (effect : EventEffect) :
    Nat → Nat → List Cursor → Cursor → Bool
  | 0, _, _, _ => false
  | fuel+1, forks, ks, c => (p.fetch c).any fun i =>
    endpoint c i effect || (onward k answer (watched effect) c ks i.op).any fun ds =>
      let cost := ds.length - 1
      !ds.isEmpty && cost ≤ forks &&
        ds.all (forces p k answer effect fuel (forks-cost) (frames c ks i.op))

private theorem forces_sound {p : Program} {s : State} {base : Store} {c : Cursor}
    {k : Slot} {answer fuel forks : Nat} {ks stack : List Cursor} {effect : EventEffect}
    (valid : validProfile p s.names = true) (ok : forces p k answer effect fuel forks ks c = true)
    (cur : s.cursor = some c) (saved : s.stack = ks ++ stack)
    (val : s.regs.read k = answer)
    (same : (watched effect).map s.regs.read = (watched effect).map base.read) :
    ∃ n t, replay p s (List.replicate n .advance) = some t ∧ Outcome p base t effect := by
  induction fuel generalizing s c ks forks <;> simp only [forces] at ok
  · contradiction
  rename_i fuel ih
  cases fetch : p.fetch c <;> simp only [fetch,Option.any_none,Option.any_some] at ok <;> try contradiction
  rename_i i
  rcases Bool.or_eq_true_iff.mp ok with hit | ok
  · exact ⟨0,s,rfl,endpoint_sound cur fetch same hit⟩
  cases safe : onward k answer (watched effect) c ks i.op <;> simp [safe] at ok
  obtain ⟨u,step,names,stk,⟨d,mem,atD⟩,kept,eq⟩ := onward_sound valid saved val safe ok.1.1
  obtain ⟨n,t,path,out⟩ := ih (names.symm ▸ valid) (ok.2 d mem) atD stk kept (eq.trans same)
  exact ⟨n+1,t,by simp [List.replicate_succ,replay,transition,cur,fetch,step,path],out⟩

/-- Check the effect-producing side of the intervention. For a lockout
avoidance claim this is a different answer at the very same prompt. -/
def checkGrant (p : Program) (pos : Cursor) (answer : Nat) (effect : EventEffect) (want : Bool) :=
  (p.fetch pos).any fun ins => match ins.op with
  | .menu k opts =>
    answer < opts.size && watched effect != some k &&
      (List.range opts.size).any fun j =>
        (j == answer) == want && forces p k j effect 800 12 [] ⟨pos.scene,pos.pc+1⟩
  | _ => false

theorem checkGrant_sound {p : Program} {pos : Cursor} {answer : Nat} {effect : EventEffect}
    {want : Bool} {s : State} (ok : checkGrant p pos answer effect want = true)
    (cur : s.cursor = some pos) (valid : validProfile p s.names = true) :
    ∃ j n t, (j == answer) = want ∧
      replay p s (.choose j :: List.replicate n .advance) = some t ∧
      Outcome p s.regs t effect := by
  cases fetch : p.fetch pos <;> simp [checkGrant,fetch] at ok
  split at ok <;> try contradiction
  rename_i ins k opts menu
  simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.mem_range,beq_iff_eq] at ok
  obtain ⟨⟨_,away⟩,j,lt,pol,proof⟩ := ok
  let u := {s with cursor := some ⟨pos.scene,pos.pc+1⟩, regs := s.regs.write k j}
  have step : transition p s (.choose j) = some u := by simp [transition,cur,fetch,menu,execute,guard,lt,u]
  have same : (watched effect).map u.regs.read = (watched effect).map s.regs.read := by
    cases h : watched effect <;> simp_all [Store.read_write,u]
  obtain ⟨n,t,path,out⟩ := forces_sound (s := u) (stack := s.stack) valid proof rfl rfl (by simp [u,Store.read_write]) same
  exact ⟨j,n,t,pol,by simp [replay,step,path],out⟩

/-- Inside a helper, a fabricated stack could return straight to a grant.
Check a cut around the menu and retain the return addresses of all calls
into it. The second entry of scene 7100 starts a separate helper. -/
private structure Region where
  scene : Nat
  limit : Nat
  callers : List Cursor

private def inside (r : Region) (c : Cursor) := c.scene == r.scene && c.pc < r.limit

private def collect (sc limit id : Nat) : Code → Nat → List Cursor
  | .narration .., _ => []
  | .branch n l r, base => collect sc limit id l base ++ collect sc limit id r (base+n)
  | .flat rows, base => rows.toList.enum.filterMap fun (j,i) =>
    match i.op with
    | .call dest pc => if dest == sc && pc < limit then some ⟨id,base+j+1⟩ else none
    | _ => none

private def region (p : Program) (pos : Cursor) : Region :=
  let limit := if pos.scene == 7100 && pos.pc < 470 then 470 else pos.pc + 1
  ⟨pos.scene,limit,p.sceneList.flatMap fun sc => collect pos.scene limit sc.id sc.stream 0⟩

private def cut (r : Region) (sc pc : Nat) (i : Instr) :=
  match i.op with
  | .call id j => !inside r ⟨id,j⟩ || r.callers.contains ⟨sc,pc+1⟩
  | .test _ j | .go j => !inside r ⟨sc,j⟩ || inside r ⟨sc,pc⟩
  | .jump id j => !inside r ⟨id,j⟩ || inside r ⟨sc,pc⟩
  | _ => true

private def closed (p : Program) (r : Region) :=
  GlobalInvariants.checkProgramAt p (cut r) (fun _ _ _ => true)

private def StackOK (r : Region) : Option Cursor → List Cursor → Prop
  | none, _ => True
  | some _, [] => True
  | some c, d::ds => (inside r c = true → d ∈ r.callers) ∧ StackOK r (some d) ds

private theorem callers_sound {p : Program} {r : Region} {s : State} {names : NameMode}
    (ok : closed p r = true) (reach : Reachable p {names} s) : StackOK r s.cursor s.stack := by
  apply reach.invariant (P := fun t => StackOK r t.cursor t.stack) _ (by trivial)
  rintro u t ⟨a,run⟩ h
  cases pos : u.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at run
    obtain ⟨_,_,b⟩ := Option.bind_eq_some.mp run
    obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp b
    cases e; trivial
  | some c =>
    rw [pos] at h
    cases f : p.fetch c <;> simp [transition,pos,f] at run
    rename_i i
    have edge := GlobalInvariants.checkProgramAt_sound ok (by intros; rfl) f
    have move : ∀ d, (inside r d = true → inside r c = true) → StackOK r (some d) u.stack := by
      intro d imp
      cases eq : u.stack with
      | nil => trivial
      | cons => rw [eq] at h; exact ⟨fun k => h.1 (imp k),h.2⟩
    have next := move ⟨c.scene,c.pc+1⟩ (by simp [inside]; omega)
    revert edge
    apply execute_cases (motive := fun op _ v =>
      cut r c.scene c.pc {i with op} = true → StackOK r v.cursor v.stack) run
    all_goals intros; try exact next
    all_goals try exact True.intro
    all_goals rename_i edge; simp [cut] at edge
    case ret =>
      cases st : u.stack with
      | nil => exact True.intro
      | cons => rw [st] at h; exact h.2
    case call => exact ⟨fun yes => edge.resolve_left (by simp [yes]),next⟩
    case test => split; exact next; exact move _ (fun yes => edge.resolve_left (by simp [yes]))
    all_goals exact move _ (fun yes => edge.resolve_left (by simp [yes]))

/-- Return addresses in this product are exact. Only a known empty
bottom may terminate the scan with a bare return. -/
private structure Point where
  pc : Cursor
  answer : Nat
  stack : List Cursor := []
  bottom : Bool := false
  deriving DecidableEq, Hashable, Inhabited

private def edges (k : Slot) (counter : Option Slot) (x : Point) (op : Op) :
    Option (List Point) :=
  if op == .set k (.lit 0) then some [{x with pc := {x.pc with pc := x.pc.pc+1},answer := 0}]
  else if op == .ret && x.stack.isEmpty && x.bottom then some []
  else (onward k x.answer counter x.pc x.stack op).map fun ds =>
    ds.map fun d => {x with pc := d, stack := frames x.pc x.stack op}

private def expand (p : Program) (k : Slot) (e : EventEffect) (x : Point) := do
  let i ← p.fetch x.pc
  guard (misses x.pc i.line e)
  edges k (watched e) x i.op

private abbrev Table := Std.HashSet Point

private def search (p : Program) (k : Slot) (e : EventEffect) :
    Nat → List Point → Table → Option Table
  | 0, _, _ => none
  | _+1, [], seen => some seen
  | n+1, x::xs, seen =>
    if seen.contains x then search p k e n xs seen else
    match expand p k e x with
    | none => none
    | some ys => search p k e n (ys ++ xs) (seen.insert x)

private def roots (r : Region) (pos : Cursor) (answer : Nat) : List Point :=
  let x : Point := ⟨{pos with pc := pos.pc+1},answer,[],false⟩
  if r.callers.isEmpty then [x] else
    {x with bottom := true} :: r.callers.map fun d => {x with stack := [d]}

private def quietArm (p : Program) (k : Slot) (e : EventEffect) (xs : List Point) :=
  (search p k e 60000 xs {}).any fun tab =>
    xs.all tab.contains && tab.toList.all fun x =>
      (expand p k e x).any fun ds => ds.all tab.contains

def checkNoGrant (p : Program) (pos : Cursor) (answer : Nat) (e : EventEffect) (want : Bool) :=
  (p.fetch pos).any fun ins => match ins.op with
  | .menu k opts =>
    let r := region p pos
    answer < opts.size && watched e != some k &&
      (r.callers.isEmpty || (inside r pos && closed p r)) &&
      (List.range opts.size).any fun j =>
        (j == answer) != want && quietArm p k e (roots r pos j)
  | _ => false

variable {p : Program} {e : EventEffect} {k : Slot} {s t : State} {x : Point} {tail : List Cursor}

private theorem edge_sound {op : Op} {ys : List Point}
    (valid : validProfile p s.names = true) (saved : s.stack = x.stack ++ tail)
    (bottom : x.bottom = true → tail = []) (val : s.regs.read k = x.answer)
    (away : watched e ≠ some k) (ok : edges k (watched e) x op = some ys)
    (run : execute p s x.pc op .advance = some t) (on : t.cursor.isSome = true) :
    ∃ y ∈ ys, t.cursor = some y.pc ∧ t.stack = y.stack ++ tail ∧
      (y.bottom = true → tail = []) ∧ t.regs.read k = y.answer ∧
      (watched e).map t.regs.read = (watched e).map s.regs.read ∧ t.names = s.names := by
  by_cases reset : op = .set k (.lit 0)
  · subst op
    simp [edges,execute] at ok run
    subst ys t
    cases h : watched e <;> simp_all [Store.read_write,Expr.eval]
  simp only [edges,beq_false_of_ne reset,Bool.false_eq_true,if_false] at ok
  split at ok
  · rename_i h
    simp at h
    simp [h.1.1,execute,saved,h.1.2,bottom h.2,title] at run
    cases run; contradiction
  obtain ⟨ds,safe,rfl⟩ := Option.map_eq_some.mp ok
  have more : ds ≠ [] := by
    rintro rfl
    cases op <;> simp [onward,successors,execute] at safe run
    · split at safe <;> simp at safe
    · cases run; contradiction
  obtain ⟨u,step,names,stk,⟨d,mem,cur⟩,v,eq⟩ := onward_sound (p := p) valid saved val safe more
  cases Option.some.inj (step.symm.trans run)
  exact ⟨_,List.mem_map.mpr ⟨d,mem,rfl⟩,cur,stk,bottom,v,eq,names⟩

/-- Throughout the entire automatic suffix, including the next input,
the watched register stays unchanged and a watched line is never visited. -/
def NoGrant (p : Program) (base : Store) (start : State) (e : EventEffect) :=
  ∀ n t, replay p start (List.replicate n .advance) = some t → t.cursor.isSome = true →
    (watched e).map t.regs.read = (watched e).map base.read ∧
      ∃ c i, t.cursor = some c ∧ p.fetch c = some i ∧ misses c i.line e = true

private theorem follow {tab : Table} (closure : ∀ y ∈ tab,
    ∃ ys, expand p k e y = some ys ∧ ∀ z ∈ ys, z ∈ tab)
    (away : watched e ≠ some k) {base : Store}
    (member : x ∈ tab) (cur : s.cursor = some x.pc)
    (valid : validProfile p s.names = true) (saved : s.stack = x.stack ++ tail)
    (bottom : x.bottom = true → tail = []) (val : s.regs.read k = x.answer)
    (same : (watched e).map s.regs.read = (watched e).map base.read) :
    NoGrant p base s e := by
  intro n t
  induction n generalizing s x with
  | zero =>
    intro run _
    cases run
    obtain ⟨ys,h,_⟩ := closure x member
    obtain ⟨i,f,r⟩ := Option.bind_eq_some.mp h
    exact ⟨same,_,_,cur,f,by simp [guard] at r; split at r <;> first | assumption | contradiction⟩
  | succ n ih =>
    rw [List.replicate_succ,replay]
    intro run on
    obtain ⟨u,step,path⟩ := Option.bind_eq_some.mp run
    have live : u.cursor.isSome = true := by
      cases z : u.cursor with
      | some => rfl
      | none =>
        cases n with
        | zero => cases path; simp [z] at on
        | succ => simp [List.replicate_succ,replay,transition,z,enterTitle] at path
    obtain ⟨ys,h,keep⟩ := closure x member
    obtain ⟨i,f,r⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,ed⟩ := Option.bind_eq_some.mp r
    have ex : execute p s x.pc i.op .advance = some u := by simpa [transition,cur,f] using step
    obtain ⟨y,mem,loc,stk,bt,v,eq,names⟩ := edge_sound valid saved bottom val away ed ex live
    exact ih (keep y mem) loc (names.symm ▸ valid) stk bt v (eq.trans same) path on

private theorem root {pos : Cursor} {r : Region} {names : NameMode} (j : Nat)
    (ok : (r.callers.isEmpty || (inside r pos && closed p r)) = true)
    (reach : Reachable p {names} s) (cur : s.cursor = some pos) :
    ∃ x ∈ roots r pos j, ∃ tail, x.pc = ⟨pos.scene,pos.pc+1⟩ ∧ x.answer = j ∧
      s.stack = x.stack ++ tail ∧ (x.bottom = true → tail = []) := by
  unfold roots
  split
  · exact ⟨_,List.mem_singleton_self _,s.stack,rfl,rfl,rfl,by simp⟩
  rename_i ne
  obtain ⟨inside',checked⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left ne)
  have good := callers_sound checked reach
  rw [cur] at good
  cases eq : s.stack with
  | nil => exact ⟨_,List.mem_cons_self ..,[],rfl,rfl,rfl,by simp⟩
  | cons d ds =>
    rw [eq] at good
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,good.1 inside',rfl⟩),ds,rfl,rfl,rfl,by simp⟩

/-- Only the caller context comes from a reachable state. All incoming
registers, valid name profiles and system command modes are arbitrary. -/
theorem checkNoGrant_sound {pos : Cursor} {answer : Nat} {want : Bool}
    (ok : checkNoGrant p pos answer e want = true)
    {u : State} {names : NameMode} (reach : Reachable p {names} u) (loc : u.cursor = some pos)
    (cur : s.cursor = some pos) (stk : s.stack = u.stack) (valid : validProfile p s.names = true) :
    ∃ j t, (j == answer) = !want ∧ transition p s (.choose j) = some t ∧ NoGrant p s.regs t e := by
  cases f : p.fetch pos <;> simp only [checkNoGrant,f,Option.any_none,Option.any_some] at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i ins k opts menu
  simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨_,away⟩,cutOK⟩,j,lt,pol,h⟩ := ok
  obtain ⟨x,mem,tail,pc,v,saved,bt⟩ := root j cutOK reach loc
  unfold quietArm at h
  cases ht : search p k e 60000 (roots (region p pos) pos j) {} <;> simp [ht] at h
  rename_i tab
  let t := {s with cursor := some ⟨pos.scene,pos.pc+1⟩, regs := s.regs.write k j}
  refine ⟨j,t,by cases want <;> simp_all,by simp [t,transition,cur,f,menu,execute,guard,lt],?_⟩
  refine follow (s := t) (base := s.regs) (tab := tab) (x := x) (tail := tail) ?_ away (h.1 x mem)
    (by simp [t,pc]) valid (stk.trans saved) bt (by simp [t,Store.read_write,v])
    (by cases he : watched e <;> simp_all [t,Store.read_write])
  intro y m
  have b := h.2 y m
  cases he : expand p k e y <;> simp [he] at b ⊢; exact b


/-- The school invitation branch enters the separate Kouko scene. -/
def invitation (p : Program) (pos : Cursor) :=
  pos == ⟨6444,319⟩ &&
    (p.fetch pos).map Instr.op == some (.test (.bin .eq (.read ⟨.f,29⟩) (.lit 1)) 321) &&
    (p.fetch ⟨6444,320⟩).map Instr.op == some (.jump 7300 0)

theorem invitation_sound {p : Program} {pos : Cursor} {s : State}
    (ok : invitation p pos = true) (cur : s.cursor = some pos) :
    if s.regs.read ⟨.f,29⟩ = 1 then
      replay p s [.advance,.advance] = some {s with cursor := some ⟨7300,0⟩}
    else transition p s .advance = some {s with cursor := some ⟨6444,321⟩} := by
  simp only [invitation,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨rfl,hf⟩,hg⟩ := ok
  obtain ⟨_,f,op⟩ := Option.map_eq_some.mp hf
  obtain ⟨_,g,j⟩ := Option.map_eq_some.mp hg
  split <;> rename_i h <;> simp [replay,transition,cur,f,op,execute,Expr.eval,h,g,j,truth]

end ChoiceImpact
end Clannad.Verify
