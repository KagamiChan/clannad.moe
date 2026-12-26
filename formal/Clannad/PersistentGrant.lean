import Clannad.PersistentAward
import Clannad.SkipCut

namespace Clannad.Verify.PersistentGrant
open Planner

/-- Check both arms without guessing the store. The stack contains only
return addresses pushed since the grant, so a return into the caller's
unknown continuation cannot manufacture a hit. -/
private def follows (next : Cursor → List Cursor → Bool) (c : Cursor) (ks : List Cursor) :
    Op → Bool
  | .set .. | .nar .. | .event .. | .syscom .. => next ⟨c.scene,c.pc+1⟩ ks
  | .go j => next ⟨c.scene,j⟩ ks
  | .test _ j => next ⟨c.scene,c.pc+1⟩ ks && next ⟨c.scene,j⟩ ks
  | .call sc j => next ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks)
  | .ret => match ks with
    | [] => false
    | k :: tail => next k tail
  | _ => false

private def reaches (p : Program) (target : Cursor) : Nat → Cursor → List Cursor → Bool
  | 0, _, _ => false
  | n+1, c, ks =>
    (c == target && ks.isEmpty) ||
    (p.fetch c).any fun i => follows (reaches p target n) c ks i.op

private theorem follows_sound {p : Program} {s : State} {c : Cursor} {i : Instr}
    {ks base : List Cursor} {next : Cursor → List Cursor → Bool}
    (pos : s.cursor = some c) (stk : s.stack = ks ++ base)
    (fetch : p.fetch c = some i) (ok : follows next c ks i.op = true) :
    ∃ t d us, transition p s .advance = some t ∧ t.cursor = some d ∧
      t.stack = us ++ base ∧ next d us = true := by
  cases op : i.op <;> simp [op,follows] at ok
  all_goals simp [transition,pos,fetch,op,execute,stk]
  all_goals try exact ⟨_,rfl,ok⟩
  all_goals try exact ok
  · split <;> simp [ok]
  · cases ks <;> simp_all

private theorem reaches_sound {p : Program} {target c : Cursor} {n : Nat} {s : State}
    {ks base : List Cursor} (ok : reaches p target n c ks = true)
    (pos : s.cursor = some c) (stk : s.stack = ks ++ base) :
    ∃ k t, replay p s (List.replicate k .advance) = some t ∧
      t.cursor = some target ∧ t.stack = base := by
  induction n generalizing c ks s with
  | zero => contradiction
  | succ n ih =>
    simp only [reaches,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
    rcases ok with ⟨rfl,rfl⟩ | next
    · exact ⟨0,s,rfl,pos,stk⟩
    cases fetch : p.fetch c <;> simp [fetch] at next
    obtain ⟨t,d,us,step,cur,stack,pass⟩ := follows_sound pos stk fetch next
    obtain ⟨k,u,path,hit,done⟩ := ih pass cur stack
    exact ⟨k+1,u,by simp [List.replicate_succ,replay,step,path],hit,done⟩

def write (p : Program) (a : PersistentClaim) (w : Cursor) (i : Nat) :=
  a.change == PersistentAward.changed w i (.lit 1) && i != 0 &&
    (p.fetch w).map Instr.op == some (.set ⟨.g,i⟩ (.lit 1))

/-- The outcome is exactly a changing write of one, including on stores
outside the reachable set. No other register (including G0) changes. -/
theorem write_sound {p : Program} {a : PersistentClaim} {w : Cursor} {i : Nat}
    (ok : write p a w i = true) {s : State} (cur : s.cursor = some w) :
    (a.change.matches s .advance = true ↔ s.regs.read ⟨.g,i⟩ ≠ 1) ∧
    ∃ t, transition p s .advance = some t ∧ t.cursor = some ⟨w.scene,w.pc+1⟩ ∧ t.stack = s.stack ∧
      t.regs = s.regs.write ⟨.g,i⟩ 1 ∧ t.regs.read ⟨.g,0⟩ = s.regs.read ⟨.g,0⟩ := by
  simp only [write,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨ins,fetch,op⟩ := Option.map_eq_some.mp ok.2
  simp [ok.1.1,PersistentAward.changed,Observation.matches,cur,Expr.eval,truth,transition,fetch,op,execute,Store.read_write,Ne.symm ok.1.2]

private def mapped (c : Catalog) (x : PersistentBinding) :=
  (sitesFor c x.card).any fun z =>
    z.site == x.site && z.prior.isNone && z.excludedChoices.isEmpty

def direct (c : Catalog) (a : PersistentClaim) (x : PersistentBinding) (q : SkipCut.Scope) :=
  mapped c x && x.site == ({cursor := a.change.cursor,scope := q} : Observation) &&
  x.write.isNone && x.span == 1 &&
  x.goals.map (·.observation) == [{a.change with scope := a.change.scope.bind (requireGuard q)}]

private theorem together {a : PersistentClaim} {w : Cursor} {i : Nat}
    (ac : a.change = PersistentAward.changed w i (.lit 1)) (q : SkipCut.Scope) {s : State} (cur : s.cursor = some w) :
    ({a.change with scope := a.change.scope.bind (requireGuard q)} : Observation).matches s .advance =
      (({cursor := w,scope := q} : Observation).matches s .advance && a.change.matches s .advance) := by
  cases q with
  | none => simp [ac,Observation.matches,cur,PersistentAward.changed,requireGuard]
  | some pair =>
    rcases pair with ⟨e,b⟩
    cases b <;> by_cases he : e.eval s.regs = 0 <;> by_cases hr : s.regs.read ⟨.g,i⟩ = 1 <;> simp [ac,Observation.matches,cur,PersistentAward.changed,requireGuard,Expr.eval,truth,he,hr]

/-- At the physical write, the bounded checker accepts exactly the
declared scope intersected with actual changes. -/
theorem direct_sound {p : Program} {c : Catalog} {a : PersistentClaim} {x : PersistentBinding}
    {w : Cursor} {i : Nat} {q : SkipCut.Scope} (grant : write p a w i = true)
    (ok : direct c a x q = true) {s : State} (cur : s.cursor = some w) :
    ∃ t, transition p s .advance = some t ∧ ∀ mem,
      checkPersistentSpan p c x s mem 0 t = true ↔
        ({cursor := w,scope := q} : Observation).matches s .advance = true ∧
          s.regs.read ⟨.g,i⟩ ≠ 1 := by
  obtain ⟨iffChange,t,step,_⟩ := write_sound grant cur
  simp only [direct,write,Bool.and_eq_true,beq_iff_eq] at grant ok
  obtain ⟨⟨⟨⟨map,site⟩,_⟩,len⟩,goals⟩ := ok
  have ac := grant.1.1
  have pos : a.change.cursor = w := by rw [ac]; rfl
  rw [pos] at site
  refine ⟨t,step,fun mem => ?_⟩
  simp only [checkPersistentSpan,advanceSpan,goals,len,observe,together ac q cur,step,beq_self_eq_true,← site,← iffChange]
  cases hit : x.site.matches s .advance with
  | false => simp
  | true => cases h : a.change.matches s .advance <;> simp [PersistentAward.cardHit hit map mem]

private def remote (c : Catalog) (a : PersistentClaim) (x : PersistentBinding)
    (site : Cursor) (before : Bool) :=
  let card := ({cursor := site} : Observation)
  let goals := [({card with action := some .advance},true),(a.change,false)]
  mapped c x && x.site == card && x.write == some a.change &&
    x.goals.map (fun g => (g.observation,g.mappedCard)) == (if before then goals else goals.reverse)

def later (p : Program) (c : Catalog) (a : PersistentClaim) (x : PersistentBinding)
    (site : Cursor) :=
  remote c a x site false &&
    (p.fetch site).any (fun ins => follows (fun _ _ => true) site [] ins.op) &&
    reaches p site 1024 ⟨a.change.cursor.scene,a.change.cursor.pc+1⟩ []

/-- After the grant, uninterrupted advances reach the mapped site with
the original stack, regardless of the initial store or intervening tests. -/
theorem later_sound {p : Program} {c : Catalog} {a : PersistentClaim} {x : PersistentBinding}
    {w site : Cursor} {i : Nat} (grant : write p a w i = true)
    (ok : later p c a x site = true) {s : State} (cur : s.cursor = some w) :
    ∃ k t, replay p s (List.replicate (k+1) .advance) = some t ∧
      t.cursor = some site ∧ t.stack = s.stack ∧ (∃ u, transition p t .advance = some u) ∧
      ∀ mem, (sitesFor c x.card).any
        (fun z => z.site == x.site && z.matches t .advance mem) = true := by
  obtain ⟨_,u,step,pos,stk,_⟩ := write_sound grant cur
  simp only [later,remote,write,Bool.and_eq_true,beq_iff_eq] at grant ok
  obtain ⟨⟨⟨⟨⟨map,eq⟩,_⟩,_⟩,valid⟩,path⟩ := ok
  rw [grant.1.1] at path
  obtain ⟨k,t,run,dst,stack⟩ := reaches_sound (base := s.stack) path pos stk
  refine ⟨k,t,by simp [List.replicate_succ,replay,step,run],dst,stack,?_,?_⟩
  · cases f : p.fetch site <;> simp [f] at valid
    obtain ⟨u,_,_,done,_⟩ := follows_sound (ks := []) (base := t.stack) dst rfl f valid
    exact ⟨u,done⟩
  exact PersistentAward.cardHit (by simp [eq,Observation.matches,dst]) map

def earlier (p : Program) (c : Catalog) (a : PersistentClaim) (x : PersistentBinding)
    (site : Cursor) :=
  let w := a.change.cursor
  remote c a x site true &&
    SkipCut.check p ⟨[(w.scene,site.pc+1,w.pc)],[]⟩
      ((sitesFor c x.card).toList.filter (·.site == x.site)) {id := x.card,site := {cursor := w}}

/-- A score-dependent write need not follow every encounter. Instead,
every path from any title to the write must have executed the card. -/
theorem earlier_sound {p : Program} {c : Catalog} {a : PersistentClaim} {x : PersistentBinding}
    {site : Cursor} (ok : earlier p c a x site = true) {s t : State} (idle : s.cursor = none)
    (path : SkipCut.Avoid p ((sitesFor c x.card).toList.filter (·.site == x.site)) s t) :
    t.cursor ≠ some a.change.cursor := by
  have no := SkipCut.check_sound (Bool.and_eq_true_iff.mp ok).2 idle path .advance {}
  intro pos
  simp [CardSite.matches,Observation.matches,pos,allowsHistory] at no

/-- Use the shipped inventory, independently of the candidate VM and
the guide. Paired light awards have a separate, stronger block check. -/
def standalone : Array (Cursor × Nat) :=
  (storyWrites Generated.program).filterMap fun (_,o) => do
    let w := o.cursor
    guard (!lightBlocks.any (fun b => PersistentAward.grant b == w || PersistentAward.counter b == w))
    let some (.set ⟨.g,i⟩ (.lit 1)) := (Generated.program.fetch w).map Instr.op | none
    return (w,i)

private def unchanged (p : Program) (pos : Cursor) :=
  (p.fetch pos).map Instr.op == (Generated.program.fetch pos).map Instr.op

/-- The only non-local information is the physical observation to pair
with a grant, or the source test restricting a scoped occurrence. -/
def check (p : Program) (c : Catalog) (a : PersistentClaim) (w : Cursor) (i : Nat) : Bool :=
  write p a w i && a.bindings.any fun x =>
    let after := fun pc =>
      let pos := Cursor.mk w.scene pc
      unchanged p pos && later p c a x pos
    let restricted := fun pos taken =>
      unchanged p pos && ((p.fetch pos).map Instr.op).any fun op => match op with
        | .test e _ => direct c a x (some (e,taken))
        | _ => false
    match i with
    | 2 => restricted ⟨1518,384⟩ true
    | 42 => restricted ⟨425,9⟩ false
    | 23 => unchanged p ⟨w.scene,256⟩ && earlier p c a x ⟨w.scene,256⟩
    | 34 => after 3676
    | 40 => after 483
    | 43 => after 206
    | _ => direct c a x none

end Clannad.Verify.PersistentGrant
