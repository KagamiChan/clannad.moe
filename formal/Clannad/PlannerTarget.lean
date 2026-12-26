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

end Clannad.Verify.PlannerTarget
