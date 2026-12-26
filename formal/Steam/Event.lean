import Steam.Reduction
namespace Steam
open Lean

structure Event where
  trigger : Required.Pick
  prior : List Required.Pick
  excluded : Option Required.Pick
  arm : String
  visit : Option String

def Event.occurs (event : Event) (picks : List Required.Pick) : Bool :=
  let before := picks.takeWhile (· != event.trigger)
  match picks.drop before.length with
  | [] => false
  | _ :: later =>
    event.prior.isSublist before && !event.excluded.any picks.contains &&
    event.visit.all (fun site => later.any (·.1 == site))

namespace Event
open Required

/-- A completed choice path can end at a chapter exit or continue through
a permitted AIR handoff. Handoffs consume no menu answer. -/
inductive Path (rows : Reduction.Rows) (handoff : Nat → Option Nat) :
    Nat → List Pick → Prop where
  | stop {i row} : rows[i]? = some row → row.children.isEmpty = true → Path rows handoff i []
  | link {i row j xs} : rows[i]? = some row → row.children.isEmpty = true →
      handoff i = some j → Path rows handoff j xs → Path rows handoff i xs
  | pick {i row j xs} : rows[i]? = some row → (h : j < row.children.size) →
      Path rows handoff row.children[j] xs → Path rows handoff i ((row.site,j)::xs)

private inductive Phase where
  | before (remaining : List Pick)
  | after (visit : Option String)
  | dead
  deriving DecidableEq, Hashable

private def accepts (e : Event) (q : Phase) (xs : List Pick) :=
  match q with
  | .before prior => {e with prior}.occurs xs
  | .after visit => !e.excluded.any xs.contains && visit.all (fun site => xs.any (·.1 == site))
  | .dead => false

private def advance (e : Event) (q : Phase) (x : Pick) : Phase :=
  if e.excluded == some x then .dead else
  match q with
  | .before prior =>
    if x == e.trigger then
      if prior.isEmpty then .after e.visit else .dead
    else .before (if prior.head? == some x then prior.tail else prior)
  | .after visit => .after (visit.filter (· != x.1))
  | .dead => .dead

private theorem bdec {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp

private theorem derivative (e : Event) (q : Phase) (x : Pick) (xs : List Pick) :
    accepts e q (x::xs) = accepts e (advance e q x) xs := by
  cases q with
  | dead => simp [advance,accepts]
  | after visit =>
    cases visit with
    | none => cases he : e.excluded <;> simp [advance, accepts, he]; rename_i y; by_cases h : y = x <;> simp [h]
    | some v =>
      by_cases hv : x.1 = v <;> cases he : e.excluded <;>
        simp [advance, accepts, he, Option.filter, hv, bdec, show (v = x.1) = (x.1 = v) from propext eq_comm]
      all_goals rename_i y; by_cases h : y = x <;> simp [h]
  | before prior =>
    have ex : e.excluded.any (x::xs).contains = ((e.excluded == some x) || e.excluded.any xs.contains) := by
      cases e.excluded <;> simp [bdec]
    by_cases bad : e.excluded = some x
    · simp [advance, accepts, occurs, bad]
      split <;> simp
    by_cases first : x = e.trigger
    · subst x; cases prior <;> simp [advance, accepts, occurs, ex, bad, bdec, List.isSublist]
    cases prior <;> simp [advance, accepts, occurs, ex, bad, first, List.isSublist, bdec]
    rename_i y ys; by_cases h : y = x <;> simp [h]

private abbrev Key := Nat × Phase
private def Can (e : Event) (rows : Reduction.Rows) (link : Nat → Option Nat) (k : Key) :=
  ∃ xs, Path rows link k.1 xs ∧ accepts e k.2 xs = true

variable {rows : Reduction.Rows} {link : Nat → Option Nat} {e : Event}

private theorem unfoldCan {i row q} (fetch : rows[i]? = some row) :
    Can e rows link (i,q) ↔
      (row.children.isEmpty = true ∧
        (accepts e q [] = true ∨ ∃ j, link i = some j ∧ Can e rows link (j,q))) ∨
      ∃ j : Fin row.children.size, Can e rows link (row.children[j], advance e q (row.site,j.val)) := by
  constructor
  · rintro ⟨xs,path,ok⟩
    cases path with
    | stop f h => cases f.symm.trans fetch; exact .inl ⟨h,.inl ok⟩
    | link f h hj tail => cases f.symm.trans fetch; exact .inl ⟨h,.inr ⟨_,hj,_,tail,ok⟩⟩
    | pick f h tail =>
      cases f.symm.trans fetch
      exact .inr ⟨⟨_,h⟩,_,tail,(derivative ..).symm.trans ok⟩
  · rintro (⟨h,ok | ⟨j,hj,xs,tail,ok⟩⟩ | ⟨j,xs,tail,ok⟩)
    · exact ⟨_,.stop fetch h,ok⟩
    · exact ⟨_,.link fetch h hj tail,ok⟩
    · exact ⟨_,.pick fetch j.isLt tail,(derivative ..).trans ok⟩

private def transport {P Q : Prop} (eq : P ↔ Q) (d : Decidable P) : Decidable Q :=
  match d with
  | .isTrue h => .isTrue (eq.mp h)
  | .isFalse h => .isFalse (h ∘ eq.mpr)

private def choices {M : Type} {n : Nat} (P : Fin n → Prop)
    (ask : ∀ j, StateM M (Option (Decidable (P j)))) :
    StateM M (Option (Decidable (∃ j, P j))) := do
  let rec loop (js : List (Fin n)) : StateM M (Option (Decidable (∃ j ∈ js, P j))) := do
    match js with
    | [] => return some (.isFalse (by simp))
    | j::rest =>
      let some d ← ask j | return none
      match d with
      | .isTrue h => return some (.isTrue ⟨j,by simp,h⟩)
      | .isFalse h =>
        return (← loop rest).map (transport (by simp [h]))
  have mem (j : Fin n) : j ∈ List.finRange n :=
    List.mem_iff_getElem.mpr ⟨j.val, by simp, by simp [Fin.ext_iff]⟩
  return (← loop (List.finRange n)).map (transport (by simp [mem]))

private abbrev Result (e : Event) (rows : Reduction.Rows) (link : Nat → Option Nat) (k : Key) :=
  Option (Decidable (Can e rows link k))

private abbrev Memo (e : Event) (rows : Reduction.Rows) (link : Nat → Option Nat) :=
  Std.DHashMap Key (Result e rows link)

private def calculate (ask : ∀ k, StateM (Memo e rows link) (Result e rows link k))
    (k : Key) : StateM (Memo e rows link) (Result e rows link k) := do
  let (i,q) := k
  if dead : q = .dead then
    return some (.isFalse (by rintro ⟨_,_,bad⟩; simp [dead, accepts] at bad))
  match f : rows[i]? with
  | none => return none
  | some row =>
    if leaf : row.children.isEmpty then
      have noPick (P : Fin row.children.size → Prop) : ¬ ∃ j, P j := by
        rintro ⟨j,_⟩
        have := j.isLt; have := Array.isEmpty_iff_size_eq_zero.mp leaf; omega
      if done : accepts e q [] then
        return some (.isTrue ⟨[],.stop f leaf,done⟩)
      else
        match h : link i with
        | none => return some (.isFalse (by rw [unfoldCan f]; simp [h,done,noPick]))
        | some j => return (← ask (j,q)).map (transport (by
            rw [unfoldCan f]; simp only [leaf,h,done,noPick]; simp))
    else
      let d ← choices (fun j : Fin row.children.size =>
        Can e rows link (row.children[j], advance e q (row.site,j.val)))
        (fun j => ask (row.children[j], advance e q (row.site,j.val)))
      return d.map (transport (by rw [unfoldCan f]; simp only [leaf]; simp))

/-- A cached negative answer rules out every completion from this residual
language. An unfinished dependency or exhausted depth is never a negative. -/
private def solve (fuel : Nat) (k : Key) : StateM (Memo e rows link) (Result e rows link k) := do
  match fuel with
  | 0 => return none
  | n+1 =>
    if let some d := (← get).get? k then return d
    modify (·.insert k none)
    let d ← calculate (solve n) k
    modify (·.insert k d)
    return d

def reachable (event : Event) (graph : Reduction.Rows) (root : Nat)
    (handoff : Nat → Option Nat) : Option Bool :=
  ((solve (e := event) (rows := graph) (link := handoff) graph.size
    (root,.before event.prior)).run' {}).map fun d => @decide _ d

theorem reachable_iff {root b} (pass : e.reachable rows root link = some b) :
    b = true ↔ ∃ xs, Path rows link root xs ∧ e.occurs xs = true := by
  unfold reachable at pass
  generalize (solve (e := e) (rows := rows) (link := link) rows.size (root,.before e.prior)).run' {} = r at pass
  cases r with
  | none => contradiction
  | some d =>
    change b = true ↔ Can e rows link (root,.before e.prior)
    cases d with
    | isTrue h => cases pass; exact iff_of_true rfl h
    | isFalse h => cases pass; exact iff_of_false (Bool.false_ne_true) h

open Clannad Reduction

/-- Complete chapter play, recording exactly the menu answers in order. -/
inductive Plays (p : Compiled) : Cursor → List Cursor → Store → List Pick → Prop where
  | done {c s line} (fetch : p.program.fetch c = some ⟨line, .returnmenu⟩) : Plays p c [] s []
  | advance {c stack s d rest t xs}
      (step : transition p.program (state c stack s) .advance = some (state d rest t))
      (tail : Plays p d rest t xs) : Plays p c stack s xs
  | choose {c stack s line k opts j xs}
      (fetch : p.program.fetch c = some ⟨line, .menu k opts⟩)
      (valid : j < opts.size)
      (tail : Plays p ⟨c.scene,c.pc+1⟩ stack (s.write k j) xs) :
      Plays p c stack s ((site p c line,j)::xs)

private theorem plays_iff {p post q s} (m : Matches p rows post q s) (xs : List Pick) :
    Path rows (fun _ => none) q.2.2 xs ↔ Plays p q.1 q.2.1 s xs := by
  induction m generalizing xs with
  | exit f empty b name leaf =>
    dsimp only
    have fetch := getElem?_pos rows (_ : Nat) b
    constructor
    · intro path
      cases path with
      | stop => rw [empty]; exact .done f
      | link _ _ h => contradiction
      | pick g h => cases g.symm.trans fetch; omega
    · intro play
      cases play with
      | done => exact .stop fetch (Array.isEmpty_iff_size_eq_zero.mpr leaf)
      | choose g => simp [f] at g
      | advance step => simp [transition,state,f,execute,title] at step
  | advance move _ _ ih =>
    refine ⟨fun h => .advance move ((ih xs).mp h), ?_⟩
    intro play
    cases play with
    | done g | choose g => simp [transition,state,g,execute,title] at move
    | advance step tail =>
      rw [step] at move; simp [state] at move
      obtain ⟨rfl,rfl,rfl⟩ := move
      exact (ih _).mpr tail
  | menu f b name arity positive _ _ ih =>
    dsimp only
    have fetch := getElem?_pos rows (_ : Nat) b
    constructor
    · intro path
      cases path with
      | stop g h =>
        cases g.symm.trans fetch
        have := Array.isEmpty_iff_size_eq_zero.mp h
        omega
      | link _ _ h => contradiction
      | pick g h tail =>
        cases g.symm.trans fetch
        rw [name]
        exact .choose f (arity ▸ h) ((ih _ h _).mp tail)
    · intro play
      cases play with
      | done g => simp [f] at g
      | advance step => simp [transition,state,f,execute] at step
      | choose g valid tail =>
        simp [f] at g
        obtain ⟨rfl,rfl,rfl⟩ := g
        have j := arity.symm ▸ valid
        rw [← name]
        exact .pick fetch j ((ih _ j _).mpr tail)

theorem vm_iff {p entry root s post b} (checked : check p rows entry root s post = true)
    (pass : e.reachable rows root (fun _ => none) = some b) :
    b = true ↔ ∃ xs, Plays p ⟨entry,0⟩ [] s xs ∧ e.occurs xs = true := by
  rw [reachable_iff pass]
  exact exists_congr fun xs => and_congr_left' (plays_iff (check_sound checked) xs)

end Steam.Event
