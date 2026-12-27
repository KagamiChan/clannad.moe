import Clannad.RunMonitor
import Clannad.AchievementRoute

namespace Clannad.Verify.PlannerTarget
open RunMonitor EventNecessity

/-- The narration introducing the combo and the two Jet prompts are
attempts. Only the positive write is an unlock. Master is itself a write. -/
inductive Award where
  | combo | master | jet
  deriving DecidableEq, Repr

def Award.goal : Award → Cursor
  | .combo => ⟨2511,436⟩
  | .master => ⟨1430,544⟩
  | .jet => ⟨422,361⟩

def Award.flag : Award → Nat
  | .combo => 23
  | .master => 22
  | .jet => 121

def Award.event : Award → Option String
  | .combo => some "64HIT"
  | .master => some "Master"
  | .jet => none

private def key (a : Award) : Slot := ⟨.g,a.flag⟩

/-- G22 and G23 also have explicit resets. Check the entire program
against the unique grant, allowing those resets but no opaque writer. -/
def grant (p : Program) (a : Award) :=
  (p.fetch a.goal).map Instr.op == some (.set (key a) (.lit 1)) &&
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    i.op.destination != some (key a) || i.op == .set (key a) (.lit 0) || (Cursor.mk sc pc) == a.goal)
    (fun _ _ _ => true)

variable {p : Program} {a : Award} {s : State} {g : Solver.Graph}

theorem grant_sound (ok : grant p a) (pos : s.cursor = some a.goal) :
    ∃ t, transition p s .advance = some t ∧ t.regs.read ⟨.g,a.flag⟩ = 1 := by
  obtain ⟨i,h,op⟩ := Option.map_eq_some.mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1)
  simp [transition,pos,h,op,execute,Store.read_write,key,Expr.eval]

theorem unique_grant (ok : grant p a) {c : Cursor} {i : Instr}
    (fetch : p.fetch c = some i) (dest : i.op.destination = some ⟨.g,a.flag⟩)
    (positive : i.op ≠ .set ⟨.g,a.flag⟩ (.lit 0)) : c = a.goal := by
  have valid := GlobalInvariants.checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2
    (fun _ _ _ _ _ _ _ _ _ => rfl) fetch
  simpa [key,dest,positive] using valid

abbrev Pick := Cursor × Nat
abbrev Group := List Pick

/-- The register slices are precision hints. In particular F1123 is
computed through all the calls into 9071, not initialized at the attempt. -/
def groups : Award → List (Group × List Nat)
  | .combo => [([(⟨2506,159⟩,1)],[1123,223]), ([(⟨1418,136⟩,1)],[1123,128]),
    ([(⟨417,782⟩,0)],[1123,631]), ([(⟨418,204⟩,0),(⟨419,123⟩,2)],[1123,500]),
    ([(⟨415,696⟩,0)],[1123,2]), ([(⟨2426,54⟩,1)],[1123,220])]
  | .jet => [([(⟨416,135⟩,0)],[805,203,204,612]), ([(⟨417,345⟩,1)],[805,612]),
    ([(⟨5422,15⟩,1)],[805,410,612]), ([(⟨7600,88⟩,0)],[320,11,9,805,612,214,814,410])]
  | .master => [([(⟨1427,190⟩,0)],[105]), ([(⟨1430,510⟩,1)],[105])]

def blocked : Award → Group
  | .combo => []
  | .jet => [(⟨3422,288⟩,1),(⟨6421,49⟩,1)]
  | .master => [(⟨6424,249⟩,1)]

def pair : Group := [(⟨2417,23⟩,1),(⟨417,168⟩,1)]
def skills : Group := [(⟨1001,0⟩,0),(⟨1009,0⟩,0)]

private def shared (c : Cursor) := c == ⟨5422,15⟩ || c == ⟨7600,88⟩ || c == ⟨422,322⟩
private def scope : Slot := ⟨.f,410⟩

def need (a : Award) (ps : Group) (ks : List Nat) : Spec where
  goal := a.goal
  keys := 1089 :: ks
  watch c := if shared c && ps.any (·.1 == c) then some scope else none
  update h c x i := {first := h.first || (ps.contains (c,i) && x != 1)}
  accept h := h.first

def low : Spec where
  goal := Award.combo.goal
  keys := [1089,1123]
  absent := some 15
  update h _ _ _ := h
  accept _ := false

private def two (goal : Cursor) (keys : List Nat) (ps bad : Group) (exclusive : Bool) : Spec where
  goal := goal
  keys := 1089 :: keys
  update h c _ i :=
    {first := h.first || ps[0]? == some (c,i)
     second := h.second || ps[1]? == some (c,i)
     missed := h.missed || bad.contains (c,i)}
  accept h := !h.missed && (if exclusive then h.first != h.second else h.first && h.second)

/-- Split the skill counter proof from the scope proof to avoid a product
of unrelated registers. Every occurrence of the required physical answer
in a grant history is in scope. -/
private def skillScope : Spec where
  goal := Award.master.goal
  keys := [1089,410,11,9]
  watch _ := some scope
  update h c x i := {missed := h.missed || (skills[0]? == some (c,i) && x == 1)}
  accept h := !h.missed

def policies (a : Award) : List Spec :=
  (groups a).map (fun (ps,ks) => need a ps ks) ++ match a with
  | .combo => [low]
  | .master => [two a.goal [136,124,125,100,101,103,104] skills (blocked a) false, skillScope]
  | .jet => [two a.goal [805,205,206,612] pair [] true,
    {goal := a.goal, keys := [1089,320,9,10,11],
     update := fun h c _ i => {missed := h.missed || (blocked a).contains (c,i)}, accept := (!·.missed)},
    need a [(⟨422,322⟩,1)] [320,11,9,805,612,214,814,410]]

def certify (p : Program) (g : Solver.Graph) (a : Award) :=
  grant p a && (policies a).all (RunMonitor.check p g)

variable {xs : History} {e : Entry} {r : Store} {names : NameMode}

theorem necessity_sound (ok : certify p g a) {q : Spec} (mem : q ∈ policies a)
    (entry : e ∈ p.entries) (initial : ∀ k, q.absent = some k → r.read ⟨.g,k⟩ = 0)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some q.goal) : q.accept (RunMonitor.history q xs) = true :=
  RunMonitor.check_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q mem)
    entry r names initial run pos

theorem clear_sound (ok : certify p g .combo) (entry : e ∈ p.entries) (zero : r.read ⟨.g,15⟩ = 0)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s) :
    s.cursor ≠ some Award.combo.goal := fun pos =>
  Bool.false_ne_true (necessity_sound ok (q := low) (List.mem_append_right _ (by exact .head _))
    entry (by simpa [low] using zero) run pos)


/-- Resolve a required choice via its full observation. The April 21
and 22 shared prompts require the non-Kotomi scope, as in the monitor.
For exclusions we forbid the physical answer even outside its scope. -/
def answer (p : Program) (cat : Catalog) (id : String) (excluded := false) : Option Pick := do
  let #[z] := sitesFor cat id | none
  let c := z.site.cursor
  let some (.choose i) := z.site.action | none
  let (_,os) ← menuShape p c
  guard (i < os.size)
  unless excluded do
    let other := (Expr.bin .eq (.read scope) (.lit 1),false)
    let guardScope := if c == ⟨7600,88⟩ then requireGuard (some other) other
      else if shared c || c == ⟨1001,0⟩ then some other else none
    guard (z == {id,site := {cursor := c,action := some (.choose i),scope := guardScope}})
  return (c,i)

def bound (p : Program) (cat : Catalog) (id : String) (a : Award) :=
  let cards := sitesFor cat id
  match a with
  | .combo => AchievementRoute.checkCombo p cards (writeOnlySites p cat id)
  | .jet => AchievementRoute.checkJet p cards
  | .master => cards == #[({id,site := {cursor := a.goal}} : CardSite)]

def masterCondition (p : Program) (cat : Catalog) (id : String) :=
  let c : Cursor := ⟨1430,539⟩
  let test := Expr.bin .and (.bin .eq (.read ⟨.f,105⟩) (.lit 2)) (.bin .gt (.read ⟨.f,124⟩) (.lit 0))
  sitesFor cat id == #[{id,site := {cursor := c}}] &&
    (p.fetch c).map Instr.op == some (.test test 555) &&
    (p.fetch ⟨1430,542⟩).map Instr.op == some (.test (.bin .eq (.read ⟨.f,125⟩) (.lit 1)) 552)


namespace Policy

/-- Zero is the default answer, including on optional save-dependent menus. -/
def answer : Award → Cursor → Nat
  | .master, c => match c with
    | ⟨415,587⟩ | ⟨1417,31⟩ | ⟨1418,136⟩ | ⟨6421,49⟩ | ⟨6423,416⟩
    | ⟨1006,12⟩ | ⟨1009,13⟩ | ⟨1430,510⟩ => 1
    | ⟨1003,31⟩ | ⟨1004,113⟩ => 2
    | ⟨1005,41⟩ | ⟨1008,3⟩ => 3
    | _ => 0
  | .combo, c => match c with
    | ⟨415,587⟩ | ⟨2415,15⟩ | ⟨416,481⟩ | ⟨1417,31⟩ | ⟨1418,136⟩ | ⟨418,204⟩
    | ⟨418,262⟩ | ⟨420,41⟩ | ⟨1001,0⟩ | ⟨2422,113⟩ | ⟨2423,625⟩ | ⟨2426,54⟩
    | ⟨2503,49⟩ | ⟨2505,19⟩ | ⟨2506,159⟩ | ⟨2506,483⟩ => 1
    | ⟨419,123⟩ => 2
    | _ => 0
  | .jet, c => match c with
    | ⟨5418,140⟩ | ⟨421,26⟩ | ⟨415,587⟩ | ⟨2415,15⟩ | ⟨416,481⟩ | ⟨2417,23⟩
    | ⟨417,345⟩ | ⟨1417,31⟩ | ⟨1418,136⟩ | ⟨418,204⟩ | ⟨418,262⟩ | ⟨420,41⟩
    | ⟨1001,0⟩ | ⟨5422,15⟩ | ⟨422,322⟩ => 1
    | ⟨419,123⟩ => 2
    | _ => 0

abbrev Image := List (Slot × Option Int)

def read (r : Image) (k : Slot) :=
  (r.lookup k).getD (if k.bank == .f then some 0 else none)

structure Frame where
  pc : Cursor
  stack : List Cursor := []
  regs : Image := []
  deriving DecidableEq, Hashable

def start (a : Award) : Frame :=
  {pc := ⟨414,0⟩, regs := (key a,some 0) ::
    if a == .combo then [(⟨.g,15⟩,some 1)] else []}

def put (r : Image) (k : Slot) (v : Option Int) : Image :=
  let rest := r.filter (·.1 != k)
  if k.bank == .g then rest else (k,v) :: rest

def children (π : Cursor → Nat) (x : Frame) (o : Op) : List Frame :=
  let c := x.pc
  let n := {x with pc := ⟨c.scene,c.pc+1⟩}
  let write := fun k v => [{n with regs := put x.regs k v}]
  match o with
  | .nar .. | .event .. | .syscom .. => [n]
  | .set k e => write k (eval (read x.regs) e)
  | .nameCheck k .. => write k none
  | .test e j =>
    let dst := {x with pc := ⟨c.scene,j⟩}
    match eval (read x.regs) e with
    | none => [n,dst]
    | some v => [if v != 0 then n else dst]
  | .go j => [{x with pc := ⟨c.scene,j⟩}]
  | .jump sc j => [{x with pc := ⟨sc,j⟩}]
  | .call sc j => [{x with pc := ⟨sc,j⟩,stack := n.pc :: x.stack}]
  | .ret => match x.stack with
    | [] => []
    | d::ds => [{x with pc := d, stack := ds}]
  | .menu k os => if π c < os.size then write k (some (π c)) else []
  | _ => []

abbrev Done := Std.HashSet Frame

/-- Postorder insertion requires every successor to have already won.
In particular a cycle cannot justify itself. -/
def walk (p : Program) (a : Award) (π : Cursor → Nat) :
    Nat → List Frame → Done → Bool
  | 0, _, _ => false
  | _+1, [], done => done.contains (start a)
  | n+1, x::xs, done =>
    if x.pc == a.goal then walk p a π n xs (done.insert x) else
    match p.fetch x.pc with
    | none => false
    | some i =>
      let ys := children π x i.op
      if ys.isEmpty then false else
      let pending := ys.filter (!done.contains ·)
      if pending.isEmpty then walk p a π n xs (done.insert x)
      else walk p a π n (pending ++ x::xs) done

def check (p : Program) (a : Award) (π : Cursor → Nat) :=
  (p.entries[0]?).any (fun e => e.scene == 414 && e.guard == .lit 1) &&
  walk p a π 160000 [start a] {}

def Agree (r : Image) (s : Store) := ∀ k v, read r k = some v → s.read k = v

private theorem put_ok {r : Image} {s : Store} {k : Slot} {v : Option Int} {w : Int}
    (h : Agree r s) (e : ∀ j, v = some j → w = j) : Agree (put r k v) (s.write k w) := by
  have f (j : Slot) : (r.filter (·.1 != k)).lookup j = if j == k then none else r.lookup j := by
    clear h
    induction r with
    | nil => simp
    | cons z xs ih =>
      obtain ⟨z,u⟩ := z
      by_cases a : z = k <;> by_cases b : j = k <;> simp [b] at ih <;>
        simp [List.lookup_cons,a,b,ih,beq_false_of_ne] <;> simp_all [Ne.symm, beq_false_of_ne]
  intro j u hu
  rw [Store.read_write]
  by_cases eq : j = k
  · subst j
    cases b : k.bank <;> simp [put,b,read,List.lookup_cons,f] at hu
    all_goals simpa using e _ hu
  · rw [if_neg eq]
    apply h
    cases b : k.bank <;> simpa [read,put,List.lookup_cons,f,eq,b,beq_false_of_ne] using hu

def action (π : Cursor → Nat) (c : Cursor) : Op → Action
  | .menu .. => .choose (π c)
  | _ => .advance

inductive Succeeds (p : Program) (a : Award) (π : Cursor → Nat) : State → Prop
  | finish {s t} : s.cursor = some a.goal → transition p s .advance = some t →
      t.regs.read ⟨.g,a.flag⟩ = 1 → Succeeds p a π s
  | next {s c i t} : s.cursor = some c → p.fetch c = some i →
      transition p s (action π c i.op) = some t → Succeeds p a π t → Succeeds p a π s

def Wins (p : Program) (a : Award) (π : Cursor → Nat) (x : Frame) :=
  ∀ s : State, s.cursor = some x.pc → s.stack = x.stack → validProfile p s.names →
    Agree x.regs s.regs → Succeeds p a π s

variable {π : Cursor → Nat}

private theorem lift {x : Frame} {i : Instr} (fetch : p.fetch x.pc = some i)
    (nonempty : children π x i.op ≠ [])
    (won : ∀ y ∈ children π x i.op, Wins p a π y) : Wins p a π x := by
  intro s cur stk prof h
  have go (y : Frame) (m : y ∈ children π x i.op) (r : Store) (sys : Bool)
      (ok : transition p s (action π x.pc i.op) =
        some {s with cursor := some y.pc,stack := y.stack,regs := r,syscomEnabled := sys})
      (ag : Agree y.regs r) : Succeeds p a π s :=
    .next cur fetch ok (won y m _ rfl rfl prof ag)
  cases op : i.op <;> simp [op,children,action,-Bool.forall_bool] at nonempty go
  case ret =>
    cases eq : x.stack <;> simp [eq,-Bool.forall_bool] at nonempty go
    exact go _ s.syscomEnabled (by simp [op,transition,cur,fetch,action,execute,stk,eq]) h
  case test e j =>
    cases ev : eval (read x.regs) e with
    | none =>
      simp [ev,-Bool.forall_bool] at go
      by_cases b : e.eval s.regs = 0
      · exact go.2 _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,b]) h
      · exact go.1 _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,b]) h
    | some v =>
      have eq := eval_sound h ev
      by_cases b : v = 0 <;> simp [ev,b,-Bool.forall_bool] at go <;>
        exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,eq,b]) h
  case menu k os =>
    simp [nonempty,-Bool.forall_bool] at go
    exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,nonempty,guard])
      (put_ok (w := π x.pc) h (by simp))
  case set k e =>
    exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk])
      (put_ok h (fun _ => eval_sound h))
  case nameCheck k idx d =>
    cases n : s.names with
    | steamDefault =>
      exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,n]) (put_ok (w := truth d) h (by simp))
    | custom j =>
      simp [validProfile,n] at prof
      exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,n,prof]) (put_ok (w := truth (p.nameProfiles[j].testBit idx)) h (by simp))
  case syscom b => exact go _ b (by simp [transition,cur,fetch,op,execute,stk]) h
  all_goals exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk]) h

private theorem walk_ok {fuel todo done} (grantOK : grant p a)
    (ok : walk p a π fuel todo done) (inv : ∀ x ∈ done, Wins p a π x) :
    Wins p a π (start a) := by
  induction fuel generalizing todo done with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => exact inv _ (by simpa [walk] using ok)
    | cons x xs =>
      have add (win : Wins p a π x) (pass : walk p a π n xs (done.insert x)) :
          Wins p a π (start a) := by
        apply ih pass
        intro y hy
        simp at hy
        rcases hy with rfl | mem
        · exact win
        exact inv y mem
      rw [walk] at ok
      split at ok
      · rename_i pos
        refine add ?_ ok
        intro s cur _ _ _
        rw [eq_of_beq pos] at cur
        obtain ⟨t,step,hit⟩ := grant_sound grantOK cur
        exact .finish cur step hit
      cases fetch : p.fetch x.pc <;> simp only [fetch] at ok
      · contradiction
      split at ok
      · contradiction
      rename_i ne
      split at ok
      · rename_i all
        refine add (lift fetch (by simpa using ne) ?_) ok
        intro y mem
        apply inv
        simp at all
        simpa using all _ mem
      exact ih ok inv

def admitted (a : Award) (s : State) :=
  s.cursor.isNone && s.regs.read (key a) == 0 &&
    (a != .combo || s.regs.read ⟨.g,15⟩ == 1)

/-- One fixed policy per award. Unknown tests include both outcomes.
Only the combo needs a prior clear. No other persistent values are fixed. -/
theorem sufficient (grantOK : grant p a) (ok : check p a π) (title : admitted a s)
    (prof : validProfile p s.names) :
    ∃ t, transition p s (.enter 0) = some t ∧ Succeeds p a π t := by
  obtain ⟨entry,cert⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,get,sc,guarded⟩ : ∃ e, p.entries[0]? = some e ∧ e.scene = 414 ∧ e.guard = .lit 1 := by
    cases h : p.entries[0]? <;> simp [h] at entry ⊢
    exact entry
  simp [admitted] at title
  refine ⟨{names := s.names,cursor := some ⟨414,0⟩,regs := s.regs.filter (·.1.bank == .g)},
    by simp [transition,title.1.1,enterTitle,get,sc,guarded,Expr.eval,guard],
    walk_ok grantOK cert (by simp) _ rfl rfl prof ?_⟩
  intro k v h
  change Store.read (s.regs.filter (·.1.bank == .g)) k = v
  unfold Store.read
  rw [Store.lookupFilter s.regs (·.bank == .g)]
  by_cases b : k = key a
  · subst k
    simp [start,read,List.lookup_cons] at h
    simpa [h,key,Store.read] using title.1.2
  by_cases d : k = ⟨.g,15⟩
  · subst k
    cases a <;> simp [start,read,List.lookup_cons,beq_false_of_ne b] at h
    simpa [h,Store.read] using title.2
  cases a <;> cases z : k.bank <;>
    simp [start,read,List.lookup_cons,beq_false_of_ne b,beq_false_of_ne d,z] at h ⊢ <;> exact h

theorem Succeeds.replay_grant (win : Succeeds p a π s) :
    ∃ xs t, replay p s xs = some t ∧ t.regs.read ⟨.g,a.flag⟩ = 1 := by
  induction win with
  | finish _ step hit => exact ⟨[.advance],_,by simp [replay,step],hit⟩
  | @next s c i t _ _ step _ ih =>
    obtain ⟨xs,u,run,hit⟩ := ih
    exact ⟨action π c i.op :: xs,u,by simp [replay,step,run],hit⟩

theorem already (hit : s.regs.read ⟨.g,a.flag⟩ = 1) :
    admitted a s = false ∧ replay p s [] = some s := by
  simp [admitted,key,hit,replay]

end Policy
end Clannad.Verify.PlannerTarget
