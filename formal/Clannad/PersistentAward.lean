import Clannad.Persistent
import Clannad.PlannerEffect

namespace Clannad.Verify.PersistentAward
open Planner GlobalInvariants

private theorem through {p : Program} {s t : State} {n : Nat} {o : Observation}
    (run : replay p s (List.replicate n .advance) = some t)
    (hit : o.matches t .advance = true) (mem : Choices) (os : List Observation)
    (small : os = [] ∨ os = [o]) :
    ∃ m rest, advanceSpan p s mem os n = some (t,m,rest) ∧ observe t .advance rest = [] := by
  induction n generalizing s mem os with
  | zero =>
    have eq : s = t := Option.some.inj run
    refine ⟨mem,os,by rw [eq]; rfl,?_⟩
    rcases small with rfl | rfl <;> simp [observe,hit]
  | succ n ih =>
    simp only [List.replicate_succ,replay,Option.bind_eq_bind] at run
    cases step : transition p s .advance <;> simp [step] at run
    simp only [advanceSpan,Option.bind_eq_bind,step,Option.some_bind]
    apply ih run
    rcases small with rfl | rfl <;> simp [observe] <;> split <;> simp

def grant (b : LightBlock) : Cursor := ⟨b.gate.scene,b.gate.pc+1⟩

def counter (b : LightBlock) : Cursor := ⟨b.gate.scene,b.finish⟩

private def changed (atPC : Cursor) (i : Nat) (value : Expr) : Observation :=
  ⟨atPC,some .advance,none,some (.bin .ne (.read ⟨.g,i⟩) value,true),0⟩

private def path (b : LightBlock) : List Observation :=
  let clear := Expr.bin .eq (.read ⟨.g,b.effect.flag⟩) (.lit 0)
  [⟨b.gate,some .advance,some (clear,true),none,0⟩,
   ⟨grant b,some .advance,none,some (clear,true),0⟩,{cursor := counter b}]

/-- Both outcomes must refer to the same unconditional card. In particular,
a scope that happens to hold on one sample is insufficient. -/
def aligned (c : Catalog) (b : LightBlock) (a d : PersistentBinding) :=
  a.card == d.card && a.site == ({cursor := counter b} : Observation) &&
  d.site == a.site && a.write.isNone && d.write.isNone &&
  a.span == b.finish-b.gate.pc+1 && d.span == 1 &&
  a.goals.map (·.observation) == path b &&
  d.goals.map (·.observation) == [changed (counter b) 0 (lightValue b.effect.orbs)] &&
  (sitesFor c a.card).any fun site =>
    site.site == a.site && site.prior.isNone && site.excludedChoices.isEmpty

def check (p : Program) (c : Catalog) (b : LightBlock) (a d : PersistentClaim) :=
  checkLight p b && isMonotoneSlot ⟨.g,b.effect.flag⟩ &&
  a.change == changed (grant b) b.effect.flag (.lit 1) &&
  d.change == changed (counter b) 0 (lightValue b.effect.orbs) &&
  a.bindings.any fun x => d.bindings.any (aligned c b x)

private theorem cardHit {c : Catalog} {x : PersistentBinding} {s : State}
    (hit : x.site.matches s .advance = true)
    (ok : (sitesFor c x.card).any (fun site =>
      site.site == x.site && site.prior.isNone && site.excludedChoices.isEmpty) = true)
    (mem : Choices) :
    (sitesFor c x.card).any (fun z => z.site == x.site && z.matches s .advance mem) = true := by
  simp only [← Array.any_toList,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none,Array.isEmpty_iff] at ok ⊢
  obtain ⟨z,hz,⟨eq,no⟩,empty⟩ := ok
  exact ⟨z,hz,eq,by simp [CardSite.matches,eq,hit,no,empty]; rfl⟩

/-- Every first visit admits both bounded persistent checks on one run,
regardless of choice history. The granted bit survives every continuation. -/
theorem check_sound {p : Program} {c : Catalog} {b : LightBlock} {a d : PersistentClaim}
    (vm : checkMonotone p = true) (ok : check p c b a d = true)
    {s : State} (cur : s.cursor = some b.gate) (zero : s.regs.read ⟨.g,b.effect.flag⟩ = 0) :
    ∃ x ∈ a.bindings, ∃ y ∈ d.bindings, ∃ n mid t first,
      transition p s .advance = some first ∧ a.change.matches first .advance = true ∧
      d.change.matches mid .advance = true ∧
      x.card = y.card ∧ n < x.span ∧ replay p s (List.replicate n .advance) = some mid ∧
      transition p mid .advance = some t ∧ Applies b s t ∧
      (∀ mem, checkPersistentSpan p c x s mem n t = true ∧
        checkPersistentSpan p c y mid mem 0 t = true) ∧
      ∀ u, Reachable p t u → u.regs.read ⟨.g,b.effect.flag⟩ = 1 := by
  simp only [check,Bool.and_eq_true,← Array.any_toList,List.any_eq_true,Array.mem_toList,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨light,mono⟩,ac⟩,dc⟩,x,hx,y,hy,pair⟩ := ok
  obtain ⟨u,v,n,mid,t,one,uc,ur,two,run,bound,dst,last,effect⟩ := checkLight_first light cur zero
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at pair
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨card,site⟩,ys⟩,_⟩,_⟩,len⟩,short⟩,xg⟩,yg⟩,mapped⟩ := pair
  have delta : (changed (counter b) 0 (lightValue b.effect.orbs)).matches mid .advance = true := by
    by_cases sign : b.effect.orbs = 1 <;> simp [changed,counter,Observation.matches,dst,lightValue,Expr.eval,sign,truth] <;> omega
  refine ⟨x,hx,y,hy,n+2,mid,t,u,one,?_,dc.symm ▸ delta,card,by omega,?_,last,effect,?_,?_⟩
  · simp [ac,changed,grant,Observation.matches,uc,ur,zero,Expr.eval,truth]
  · simp [List.replicate_succ,replay,one,two,run]
  · intro mem
    have hit : x.site.matches mid .advance = true := by simp [site,counter,Observation.matches,dst]
    have found := cardHit hit mapped
    constructor
    · have goals : observe u .advance (observe s .advance (path b)) = [x.site] := by
        simp [path,observe,Observation.matches,cur,uc,ur,grant,zero,Expr.eval,truth,site]
      simp only [checkPersistentSpan,xg,advanceSpan,Option.bind_eq_bind,one,two,Option.some_bind,goals]
      obtain ⟨m,rest,span,done⟩ := through run hit (recordChoice p (recordChoice p mem s .advance) u .advance) [x.site] (.inr rfl)
      simp only [span,if_pos (show x.span > 0 by omega),done,found,last,List.isEmpty,beq_self_eq_true,Bool.and_true]
    · rw [card] at found
      simp only [checkPersistentSpan,yg,advanceSpan,ys,found,short,observe,delta,last,beq_self_eq_true]
      rfl
  · intro w reach
    apply (checkMonotone_sound vm).1 reach _ mono
    simp only [Applies,zero,if_true] at effect
    simp only [checkLight,Bool.and_eq_true,decide_eq_true_eq] at light
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,hi⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := light
    simpa using effect.2.2 b.effect.flag pos hi

/-- Even paths that interrupt or re-enter elsewhere cannot repeat the grant.
The two distinct wish sites share one flag and exclude each other. -/
theorem no_regrant {p : Program} {c : Catalog} {b : LightBlock} {a d : PersistentClaim}
    (vm : checkLightOrbs p = true) (ok : check p c b a d = true)
    {names : NameMode} {s t u : State} (reach : Reachable p {names} s)
    (cur : s.cursor = some (grant b)) (step : transition p s .advance = some t)
    (later : Reachable p t u) (other : LightBlock) (mem : other ∈ lightBlocks)
    (same : other.effect.flag = b.effect.flag) : u.cursor ≠ some (grant other) := by
  simp only [check,checkLight,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨light,mono⟩,_⟩,_⟩,_⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,_⟩,_⟩,_⟩,_⟩,_⟩,write⟩,_⟩,_⟩ := light
  have plain : checkGrant p (grant b) ⟨b.effect.flag,0⟩ = true := by
    simp only [checkGrant,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨⟨trivial,Nat.ne_of_gt pos⟩,write⟩
  obtain ⟨v,exec,regs,_⟩ := checkGrant_sound plain cur
  have eq := Option.some.inj (step.symm.trans exec)
  have inv := checkLightOrbs_sound vm names (reachableTrans reach (.cons ⟨_,step⟩ later))
  simp only [checkLightOrbs,Bool.and_eq_true] at vm
  have one := (checkMonotone_sound vm.1.1.1).1 later _ mono (by simp [eq,regs,Store.read_write])
  rw [← same] at one
  intro atOther
  simp only [lightBlocks,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩
  · exact absurd (one.symm.trans (inv.atGainSet g hg atOther)) (by decide)
  · exact absurd (one.symm.trans (inv.atSpendSet g hg atOther)) (by decide)

end Clannad.Verify.PersistentAward
