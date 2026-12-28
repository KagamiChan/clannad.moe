import Clannad.RunMonitor

namespace Clannad.Verify.RouteDeadline
open EventNecessity Solver

inductive Policy where
  | library | later | early | last
  deriving DecidableEq, Repr

def Policy.goal : Policy → Cursor
  | .library => ⟨4800,104⟩
  | _ => ⟨5430,2670⟩

private def keys : Policy → List Nat
  | .library => [1089,400,404,405,410]
  | .later => [1089,1110,501,504]
  | .early => [1089,1110,3,405,9,501,504]
  | .last => [1089,1110,501,504]

abbrev Progress := RunMonitor.Progress

private def follow : Cursor := ⟨5418,140⟩
def date : Slot := ⟨.f,1110⟩

def laterMenu (c : Cursor) : Policy → Bool
  | .library => c == ⟨416,190⟩
  | .later => c == ⟨419,123⟩
  | _ => false

def miss (q : Policy) (h : Progress) (c : Cursor) (day : Int) (i : Nat) : Bool :=
  let april18 := (c == ⟨418,204⟩ && i != 0) || (c == follow && day == 18 && i != 1)
  match q with
  | .library => (c == ⟨415,214⟩ || c == ⟨415,373⟩) && i != 0
  | .later => april18 -- This cut holds even without the declared context restriction.
  | .early => h.first && !h.second && april18
  | .last => !h.first && ((c == ⟨419,123⟩ && i != 2) || (c == follow && day == 19 && i != 1))

def takeLater (q : Policy) (c : Cursor) (i : Nat) :=
  laterMenu c q && i == (if q == .library then 0 else 2)

def finishLater (c : Cursor) (day : Int) (i : Nat) :=
  c == follow && day == 19 && i == 1

def observe (q : Policy) (h : Progress) (c : Cursor) (day : Int) (i : Nat) : Progress :=
  { first := h.first || (i == 0 &&
      ((q == .early && c == ⟨416,481⟩) || (q == .last && c == ⟨418,204⟩)))
    second := if q == .later then
      (h.missed && takeLater q c i) || (h.second && !finishLater c day i)
    else h.second || (q == .early && c == ⟨4418,493⟩ && i == 0)
    missed := miss q h c day i || (h.missed && !takeLater q c i) }

def history (q : Policy) : History → Progress
  | [] => {}
  | (s,i)::xs => observe q (history q xs) (s.cursor.getD default) (s.regs.read date) i

private def monitor (q : Policy) : RunMonitor.Spec where
  goal := q.goal
  keys := keys q
  watch c := if c == follow && q != .library then some date else none
  update := observe q
  accept h := !h.missed && (q != .later || !h.second)
  guardFrame g pc stack get :=
    g.vertex follow != pc || q == .library ||
      (get date == some 18 && stack.head? == some (g.vertex ⟨418,207⟩)) ||
      (get date == some 19 && stack.head? == some (g.vertex ⟨419,131⟩))

def check (p : Program) (g : Graph) (q : Policy) := RunMonitor.check p g (monitor q)

private theorem sameHistory (q : Policy) (xs : History) :
    RunMonitor.history (monitor q) xs = history q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [RunMonitor.history,history,ih]
    by_cases h : a.1.cursor.getD default = follow
    · cases q <;> simp [monitor,h,observe,miss,finishLater]
    · simp [monitor,h,observe,miss,finishLater,beq_false_of_ne]

variable {p : Program} {g : Graph} {q : Policy} {xs : History} {s : State}

/-- Starting from any single entry with arbitrary persistent values and
names, a route award cannot be reached with a pending missed deadline.
For a later chance the only discharge is an actual later menu input. -/
theorem clear_sound (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some q.goal) : (history q xs).missed = false ∧
      (q = .later → (history q xs).second = false) := by
  have clear := RunMonitor.check_sound (q := monitor q) ok entry r names (by simp [monitor]) run pos
  rw [sameHistory] at clear
  cases q <;> simpa [monitor] using clear

theorem check_sound (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some q.goal) : (history q xs).missed = false :=
  (clear_sound ok entry r names run pos).1

/-- Histories are newest first. Every missed answer in the target prefix
must have a strictly later visit to the designated menu. For both last
chances the conclusion is impossible since no cursor qualifies. -/
theorem answer_cut (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode) {before after : History} {u : State} {i : Nat}
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)}
      (after ++ (u,i)::before) s)
    (pos : s.cursor = some q.goal)
    (lost : miss q (history q before) (u.cursor.getD default) (u.regs.read date) i) :
    ∃ a ∈ after, takeLater q (a.1.cursor.getD default) a.2 = true := by
  have clear := check_sound ok entry r names run pos
  clear run
  induction after with
  | nil => simp [history,observe,lost] at clear
  | cons a rest ih =>
    by_cases h : takeLater q (a.1.cursor.getD default) a.2 = true
    · exact ⟨a,by simp,h⟩
    obtain ⟨b,mem,hit⟩ := ih (by simp [history,observe,h] at clear; exact clear.2)
    exact ⟨b,List.mem_cons_of_mem _ mem,hit⟩

theorem cut_sound (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode) {before after : History} {u : State} {i : Nat}
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)}
      (after ++ (u,i)::before) s)
    (pos : s.cursor = some q.goal)
    (lost : miss q (history q before) (u.cursor.getD default) (u.regs.read date) i) :
    ∃ a ∈ after, laterMenu (a.1.cursor.getD default) q = true :=
  match answer_cut ok entry r names run pos lost with
  | ⟨a,m,h⟩ => ⟨a,m,(Bool.and_eq_true_iff.mp h).1⟩

-- Compare complete scoped observations. A matching alias must not mask
-- another physical occurrence or an extra history restriction.
private def binds (cat : Catalog) (id : String) (expected : List Observation) :=
  let sites := sitesFor cat id
  sites.size == expected.length && expected.all fun o => sites.contains {id,site := o}

private def refAt (p : Program) (cat : Catalog) (r : Guide.Ref) (o : Observation) :=
  cat.sectionsByNode[r.nodeId]? == some r.sectionId && binds cat r.nodeId [o] &&
    (menuShape p o.cursor).any fun (_,os) => o.action.all fun a =>
      match a with
      | .choose i => i < os.size
      | _ => false

private def earlyGuard (p : Program) (cat : Catalog) : Guide.ConditionFormula → Bool
  | .all #[.picked a,.not (.picked b)] =>
    refAt p cat a {cursor := ⟨416,481⟩,action := some (.choose 0)} &&
    refAt p cat b {cursor := ⟨4418,493⟩,action := some (.choose 0)}
  | _ => false

private def menu (p : Program) (cat : Catalog) (ch : Guide.Section) (owner keep : String)
    (sites : List Observation) (arity index : Nat) :=
  let children := (ch.edges.filter (·.fromId == owner)).map (·.to)
  let option := fun id i => binds cat id (sites.map fun o => {o with action := some (.choose i)})
  binds cat owner sites && sites.all (fun o => (menuShape p o.cursor).any (·.2.size == arity)) &&
    children.size == arity && children.contains keep && option keep index &&
    (List.range arity).all (fun i => children.any fun id => option id i)

private def followUp (p : Program) (cat : Catalog) (ch : Guide.Section) (id : String) (day : Int) :=
  let o : Observation := {cursor := follow,scope := some (.bin .eq (.read date) (.lit day),true)}
  ch.edges.any fun e => e.to == id && menu p cat ch e.fromId id [o] 2 1

/-- Resolve the four declared contracts by physical VM bindings, including
the two distinct day scopes on the shared follow-up prompt. -/
def policy (p : Program) (cat : Catalog) (ch : Guide.Section) (owner : String)
    (dl : Guide.RouteDeadline) : Option Policy := do
  let #[target] := routeTargets dl.route | none
  let q ← match dl.kind,dl.followUpId,dl.laterMenu,dl.«when» with
    | "hasLaterChance",none,some r,none => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨415,214⟩},{cursor := ⟨415,373⟩}] 2 0)
      guard (refAt p cat r {cursor := ⟨416,190⟩})
      pure Policy.library
    | "hasLaterChance",some id,some r,some (.not guardExpr) => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨418,204⟩}] 2 0)
      guard (earlyGuard p cat guardExpr && followUp p cat ch id 18 && refAt p cat r {cursor := ⟨419,123⟩})
      pure Policy.later
    | "lastChance",some id,none,some (.not (.picked r)) => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨419,123⟩}] 3 2)
      guard (followUp p cat ch id 19 && refAt p cat r {cursor := ⟨418,204⟩,action := some (.choose 0)})
      pure Policy.last
    | "lastChance",some id,none,some guardExpr => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨418,204⟩}] 2 0)
      guard (earlyGuard p cat guardExpr && followUp p cat ch id 18)
      pure Policy.early
    | _,_,_,_ => none
  let effect := if q == .library then Op.returnmenu else .set ⟨.g,6⟩ (.lit 1)
  guard (binds cat target [{cursor := q.goal}] && (p.fetch q.goal).map Instr.op == some effect)
  return q

end Clannad.Verify.RouteDeadline
