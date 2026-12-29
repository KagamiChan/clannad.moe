import Clannad.Verify.SaveReach

namespace Clannad.Verify.Planner
open Lean

structure SavePath where
  root : Nat
  prior : Array String
  alternatives : Array (Array String)
  implied : Array String
  outcome : Array String
  «example» : Option (Array String) := none
  followUp : Bool
  «section» : String
  individual : Bool
  deriving FromJson, Inhabited

namespace Save
open Reach

structure Test where
  gate : Gate
  yes : Nat
  no : Nat
  deriving Lean.FromJson, Inhabited

/-- Interpret the runtime decision DAG in the independent SaveReach ordering.
An edge always points backwards. Validate the history bank before eliminating
the distinction between current and transferred variables. -/
def compile (dom : Domains) (school : Array String) (tests : Array Test) : M (Option (Array Nat)) := do
  let mut roots := #[0,1]
  for t in tests do
    let some yes := roots[t.yes]? | return none
    let some no := roots[t.no]? | return none
    let g := t.gate
    match g.kind with
    | "history" =>
      let some k := g.key | return none
      let some vs := dom[k]? | return none
      unless school.contains k == g.school.getD false &&
          g.accepts.any (fun a => !a.isEmpty && a.all (·.all vs.contains)) do return none
    | "clear" => unless g.flag.isSome && g.matches.isSome do return none
    | "progress" =>
      unless g.requirement.any (fun r => r.kind == "orbs" && r.exact.isSome &&
        r.minimum.isNone && r.maximum.isNone) && g.matches.isSome do return none
    | _ => return none
    let b ← guards dom #[g]
    roots := roots.push (← either (← both b yes) (← both (← diff 1 b) no))
  return some roots

/-- Both directions, including the empty set. Comparing canonical roots
before projecting away any prefix variable preserves arbitrary intersections. -/
def exactRoot (roots : Array Nat) (index win : Nat) := roots[index]? == some win

/-- Intersect first, then ask for a prefix. Each goal may have its own
suffix, but all of them must use the same history and persistent store. -/
theorem shared_iff {D S : Type} (roots : Array Nat) (index win : D → Nat)
    (legal : S → Prop) (holds : Nat → S → Prop) (ds : List D)
    (checked : ∀ d ∈ ds, exactRoot roots (index d) (win d)) :
    (∃ s, legal s ∧ ∀ d ∈ ds, ∃ r, roots[index d]? = some r ∧ holds r s) ↔
    (∃ s, legal s ∧ ∀ d ∈ ds, holds (win d) s) := by
  have eq : ∀ d ∈ ds, roots[index d]? = some (win d) := fun d h => eq_of_beq (checked d h)
  simp +contextual [eq]

/-- Earlier occurrences are already part of the prefix. An entry write
cannot change a tested current answer at this occurrence. -/
def timing (n : Node) (tests : Array Test) :=
  tests.all fun t => t.gate.kind != "history" || t.gate.school == some true ||
    (!n.pick.any (fun kv => t.gate.key == some kv.1) &&
     !(n.seen == some true && t.gate.key == some n.id))

/-- Evaluate all roots on one replayed checkpoint before applying
completion, grouping or the selected/alternative split. -/
def evaluate (tests : Array Test) (s : Frame) (unknown : Gate → Bool := fun _ => false) : Array Bool :=
  tests.foldl (fun xs t =>
    let get := fun (i : Nat) => xs[i]?.getD false
    xs.push (if unknown t.gate then get t.yes && get t.no
      else get (if permits s t.gate then t.yes else t.no)))
    #[false,true]

/-- All requirements refer to positive choices on the complete replayed
prefix. Neither an omitted observation nor a skipped menu supplies one. -/
def allows (path : SavePath) (has : String → Bool) :=
  path.prior.all has && path.implied.all has &&
    (path.alternatives.isEmpty || path.alternatives.any (·.all has))

structure Destination where
  choice : String
  target : String
  path : SavePath
  option : Nat
  sites : Array CardSite
  flag : Option Nat
  orb : Bool
  deriving Inhabited

def observed (c : Catalog) (m : Choices) (id : String) :=
  m.current.any fun (u,i) => (sitesFor c id).any (·.site.matches u (.choose i))

def ready (c : Catalog) (s : State) (m : Choices) (d : Destination) :=
  (sitesFor c d.choice).any (·.matches s (.choose d.option) m) &&
  allows d.path (observed c m) &&
  d.flag.all (fun f => s.regs.read ⟨.g,f⟩ == 0) &&
  (d.path.outcome.isEmpty || d.path.outcome.any (observed c m))

def granted (d : Destination) (u v : State) :=
  d.flag.all (fun f => v.regs.read ⟨.g,f⟩ == 1) &&
    (!d.orb || v.regs.read ⟨.g,0⟩ == u.regs.read ⟨.g,0⟩ + 1)

structure Suffix where
  moves : Solver.Moves
  last : Action

/-- Only the intervening actions and the final observation are supplied.
There is deliberately no state, profile or history in a suffix. -/
def accepts (p : Program) (c : Catalog) (s : State) (m : Choices) (d : Destination)
    (w : Suffix) : Bool :=
  ready c s m d && Epoch.sameRun.permits (Solver.expand w.moves ++ [w.last]) &&
    (withHistoryMoves p s m (w.moves ++ [(.choose d.option,1)])).any fun (u,h) =>
      d.sites.any (·.matches u w.last h) &&
      (transition p u w.last).any (granted d u)

def shared (p : Program) (c : Catalog) (names : NameMode) (moves : Solver.Moves)
    (ds : Array Destination) (suggest : State → Choices → Destination → Option Suffix)
    (enabled : Destination → Bool := fun _ => true) :=
  validProfile p names && (withHistoryMoves p {names} {} moves).any fun (s,m) =>
    (ds.filter enabled).all fun d => (suggest s m d).any (accepts p c s m d)

/-- Every enabled destination has its own same-run suffix from the exact
replayed prefix. This includes every representative left by completion
filtering and grouping, regardless of which labels collide. -/
theorem shared_sound {p : Program} {c : Catalog} {names moves ds suggest enabled}
    (ok : shared p c names moves ds suggest enabled) :
    validProfile p names ∧ ∃ s m, withHistoryMoves p {names} {} moves = some (s,m) ∧
      Recorded p {names} {} s m ∧ Reachable p {names} s ∧
      ∀ d ∈ ds, enabled d → ready c s m d ∧
        (d.path.outcome.isEmpty ∨ ∃ id ∈ d.path.outcome, observed c m id) ∧ ∃ xs u h a v,
        Epoch.sameRun.permits (xs ++ [a]) ∧
        withHistory p s m (.choose d.option :: xs) = some (u,h) ∧
        d.sites.any (·.matches u a h) ∧ transition p u a = some v ∧ granted d u v := by
  obtain ⟨prof,h⟩ := Bool.and_eq_true_iff.mp ok
  cases start : withHistoryMoves p {names} {} moves with
  | none => simp [start] at h
  | some sm =>
    obtain ⟨s,m⟩ := sm
    simp only [start,Option.any_some,Array.all_eq_true_iff_forall_mem] at h
    rw [withHistoryMoves_eq] at start
    refine ⟨prof,s,m,rfl,withHistory_sound start,replay_sound (withHistory_replay start),?_⟩
    intro d mem live
    specialize h d (Array.mem_filter.mpr ⟨mem,live⟩)
    cases e : suggest s m d <;> simp only [e,Option.any_none,Option.any_some] at h
    · contradiction
    rename_i w
    obtain ⟨⟨r,stay⟩,last⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    cases run : withHistoryMoves p s m (w.moves ++ [(.choose d.option,1)]) with
    | none => simp [run] at last
    | some pair =>
      obtain ⟨u,b⟩ := pair
      simp only [run,Option.any_some,Bool.and_eq_true] at last
      cases step : transition p u w.last <;> simp [step] at last
      rw [withHistoryMoves_eq] at run
      exact ⟨r,by simpa only [Bool.or_eq_true, Array.any_eq_true'] using (Bool.and_eq_true_iff.mp r).2,
        _,u,b,w.last,_,stay,by simpa [Solver.expand] using run,by simpa using last.1,step,last.2⟩

end Save
end Clannad.Verify.Planner
