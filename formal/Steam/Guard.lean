import Std.Data.HashSet.Lemmas
import Steam.Reduction
import Steam.Terminal

namespace Steam.Guard
open Clannad Reduction

/-- A branch observation must agree with the actual fetched instruction.
A predicate on an unrelated register at the same PC is not evidence. -/
def label (p : Compiled) (o : Observation) : Option String := do
  let some (e,b) := o.branch | none
  let some ⟨line,.test actual _⟩ := p.program.fetch o.cursor | none
  guard (e == actual)
  return arm (site p o.cursor line) b

def AtArm (p : Compiled) (id : String) (s : Clannad.State) : Prop :=
  ∃ c line e pc, s.cursor = some c ∧ p.program.fetch c = some ⟨line,.test e pc⟩ ∧
    id = arm (site p c line) (e.eval s.regs != 0)

def Fires (p : Compiled) (id : String) (s : Clannad.State) : Prop :=
  ∃ u, Reachable p.program s u ∧ AtArm p id u

variable {p : Compiled} {s t : Clannad.State} {id : String}

private theorem hit {o : Observation} {a : Action}
    (h : label p o = some id) (m : o.matches s a = true) : AtArm p id s := by
  cases branch : o.branch <;> simp [label,branch] at h
  split at h <;> try contradiction
  simp [guard] at h
  simp [Observation.matches,branch] at m
  rename_i line e pc fetch
  split at h <;> try contradiction
  rename_i eq
  exact ⟨_,_,_,_,m.1.1.1.1,fetch, by rw [← eq,m.1.2]; exact (Option.some.inj h).symm⟩

private theorem earlier {a : Action} (run : transition p.program s a = some t)
    (later : Fires p id t) : Fires p id s :=
  later.elim fun u h => ⟨u,.cons (.act a run) h.1,h.2⟩

/-- An indexed witness really reaches this outcome in the compiled VM. -/
theorem witnessed {cert : TerminalCertificate} (ok : checkTerminal p.program cert = true)
    (mem : id ∈ cert.visits.filterMap (label p)) : Fires p id cert.initial := by
  obtain ⟨_,_,_,path,_⟩ := checkTerminal_sound ok
  suffices ∀ {x os y}, Visits p.program x os y → id ∈ List.filterMap (label p) os → Fires p id x from this path mem
  intro x os y visits
  induction visits with
  | done => simp
  | skip run _ ih => exact fun h => earlier run (ih h)
  | @hit o s a t os u m run _ ih =>
    intro h
    obtain ⟨z,mem,key⟩ := List.mem_filterMap.mp h
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.refl _, hit key m⟩
    exact earlier run (ih (List.mem_filterMap.mpr ⟨_,tail,key⟩))

variable {rows : Rows} {post : Post}

private def Live (p : Compiled) (rows : Rows) (post : Post) (u : Clannad.State) :=
  u.cursor = none ∨ ∃ c ks r i, u = state c ks r ∧ Matches p rows post (c,ks,i) r

private theorem automatic {c ks r d rest v a}
    (move : transition p.program (state c ks r) .advance = some (state d rest v))
    (run : transition p.program (state c ks r) a = some t) :
    t.cursor = none ∨ t = state d rest v := by
  cases f : p.program.fetch c <;> simp [transition,state,f] at move run
  rename_i i
  cases a <;> try exact .inr (Option.some.inj (run.symm.trans move))
  all_goals cases op : i.op <;> simp [op,execute] at run move
  all_goals cases run; exact .inl rfl

private theorem closed (empty : p.program.entries = #[]) (step : Step p.program s t)
    (live : Live p rows post s) : Live p rows post t := by
  obtain ⟨a,run⟩ := step
  rcases live with idle | ⟨c,ks,r,i,rfl,m⟩
  · cases a <;> simp [transition,idle,enterTitle,empty] at run
  cases m with
  | advance move _ next => exact (automatic move run).imp_right fun eq => ⟨_,_,_,_,eq,next⟩
  | exit fetch => cases a <;> simp [transition,state,fetch,execute] at run; cases run; exact .inl rfl
  | menu fetch b name arity pos ok all =>
    cases a <;> simp [transition,state,fetch,execute,guard] at run
    · cases run; exact .inl rfl
    split at run <;> cases run
    exact .inr ⟨_,_,_,_,rfl,all _ (by rwa [arity])⟩

def index (keys : List String) : Std.HashSet String :=
  keys.foldr (fun k acc => acc.insert k) ∅

private theorem indexed {keys : List String} (mem : id ∈ keys) : id ∈ index keys := by
  induction keys with
  | nil => contradiction
  | cons k ks ih => simpa only [index,List.foldr_cons,Std.HashSet.mem_insert,beq_iff_eq] using (List.mem_cons.mp mem).imp Eq.symm ih

/-- A missing label is forbidden at every observation, independently of
the witness inventory or the game's other score and completion checks. -/
def protect (forbidden : Std.HashSet String) (post : Post) : Post :=
  fun i key => if key ∈ forbidden then .lit false else post i key

theorem excluded {missing : Array String} {c ks r i}
    (empty : p.program.entries = #[])
    (m : Matches p rows (protect (index missing.toList) post) (c,ks,i) r)
    (absent : id ∈ missing) : ¬ Fires p id (state c ks r) := by
  rintro ⟨u,reach,d,line,e,pc,pos,fetch,rfl⟩
  have live := reach.invariant (P := Live p rows (protect (index missing.toList) post)) (fun _ _ => closed empty) (.inr ⟨_,_,_,_,rfl,m⟩)
  rcases live with idle | ⟨x,stack,s,j,rfl,ok⟩
  · simp [idle] at pos
  cases Option.some.inj pos
  cases ok with
  | menu f | exit f => simp [fetch] at f
  | advance _ seen =>
    have bad : arm (site p d line) (e.eval s != 0) ∈ index missing.toList :=
      indexed (Array.mem_toList.mpr absent)
    simp only [observed,fetch,protect,if_pos bad,Formula.eval] at seen
    contradiction

def outcomes (rows : Array Row) : List String :=
  rows.toList.flatMap fun row => match row.op with
    | .branch .. =>
      let name := s!"{row.loc.scene}+{row.loc.pc}"
      [arm name true, arm name false]
    | _ => []

/-- Check the exact partition, including multiplicity. Counts and disjointness
alone admit forged, duplicated or omitted unreachable outcomes. -/
def inventory (rows : Array Row) (found : List String) (missing : Array String) (count : Nat) :=
  found.length == count && decide (found ++ missing.toList).Nodup &&
    decide ((found ++ missing.toList).Perm (outcomes rows))

theorem inventory_sound {source found missing count}
    (ok : inventory source found missing count = true) :
    found.length = count ∧ (found ++ missing.toList).Nodup ∧
      ∀ key, key ∈ outcomes source ↔ key ∈ found ∨ key ∈ missing := by
  simp only [inventory,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,fun _ => by simp [← ok.2.mem_iff]⟩

end Steam.Guard
