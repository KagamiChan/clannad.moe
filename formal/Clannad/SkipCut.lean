import Clannad.GlobalInvariants
import Clannad.EndingFlow
import Clannad.Verify

namespace Clannad.Verify.SkipCut

/-! A backward cut for a physical menu. Between title entries, if the
declared choice has not occurred, no scoped execution may enter the cut.
During answer dispatch we allow specific *other* answers to remain live.
All incoming edges, including calls and suspended continuations, are
checked against the supplied VM. No guide IDs enter the certificate. -/

structure Cut where
  spans : List (Nat × Nat × Nat)
  dispatch : List (Cursor × List Int)

private def inside (d : Cut) (c : Cursor) :=
  d.spans.any fun (sc,lo,hi) => c.scene == sc && lo ≤ c.pc && c.pc ≤ hi

private def live (d : Cut) (c : Cursor) :=
  (d.dispatch.lookup c).getD []

private def allows (d : Cut) (c : Cursor) (v : Int) :=
  !inside d c || (live d c).contains v

private def core (d : Cut) (c : Cursor) :=
  inside d c && (live d c).isEmpty

private def plain (d : Cut) (c t : Cursor) :=
  !inside d t || core d c

private def answer : Slot := ⟨.f,1089⟩
abbrev Scope := Option (Expr × Bool)

private def active (q : Scope) (r : Store) :=
  q.all fun (e,b) => (e.eval r != 0) == b

private def preserves (q : Scope) (k : Slot) :=
  q.all fun (e,_) => Ending.readsOnly (· != k) e

private def pick (q : Scope) (c : Cursor) (i : Nat) (card : CardSite) :=
  card.site.cursor == c && card.site.action == some (.choose i) &&
  card.site.branch.isNone && card.site.scope == q && card.prior.isNone &&
  card.excludedChoices.isEmpty

private def branch (c : Cursor) (e : Expr) (j : Nat) (r : Store) :=
  if e.eval r != 0 then {c with pc := c.pc+1} else {c with pc := j}

private def narration (c : Cursor) (g : CardSite) :=
  g.site == ({cursor := c} : Observation) && g.prior.isNone && g.excludedChoices.isEmpty

private def checkOp (d : Cut) (q : Scope) (cards : List CardSite) (c : Cursor) (op : Op) : Bool :=
  let next := { c with pc := c.pc+1 }
  match op with
  | .test e j =>
    (plain d c next && plain d c ⟨c.scene,j⟩) ||
    (inside d c && Ending.readsOnly (· == answer) e &&
      (live d c).all fun v => allows d (branch c e j [(answer,v)]) v)
  | .go j => plain d c ⟨c.scene,j⟩
  | .jump sc j => plain d c ⟨sc,j⟩
  | .call sc j => (!inside d next || (q.isNone && core d c)) && plain d c ⟨sc,j⟩
  | .nar _ => plain d c next || cards.any (narration c)
  | .ret | .returnmenu => true
  | .menu k os => !inside d next || (k == answer && preserves q k &&
      (List.range os.size).all fun i => allows d next i || cards.any (pick q c i))
  | .set k _ | .dialog k | .nameCheck k .. =>
    !inside d next || (core d c && preserves q k)
  | _ => plain d c next

private def scan (p : Program) (d : Cut) (q : Scope) (cards : List CardSite) :=
  GlobalInvariants.checkProgramAt p (fun sc pc i => checkOp d q cards ⟨sc,pc⟩ i.op)
    (fun sc b n => (List.range' b n).all fun j => checkOp d q cards ⟨sc,j⟩ (.nar none))

def check (p : Program) (d : Cut) (cards : List CardSite) (target : CardSite) :=
  core d target.site.cursor && p.entries.all (fun e => !inside d ⟨e.scene,0⟩) &&
    scan p d target.site.scope cards

variable {d : Cut} {p : Program} {q : Scope} {cards : List CardSite} {c t : Cursor}
  {s u : State} {a : Action} {r : Store}

private def Safe (d : Cut) (q : Scope) (c : Cursor) (r : Store) :=
  active q r = true → allows d c (r.read answer) = true

private theorem free (h : inside d c = false) : Safe d q c r :=
  fun _ => by simp [allows,h]

private theorem blocked (h : core d c = true) (safe : Safe d q c r) :
    active q r ≠ true := by
  simp [core] at h
  exact fun on => by simpa [allows,h.1,h.2] using safe on

private theorem move (safe : Safe d q c r) (h : plain d c t = true) : Safe d q t r := by
  simp only [plain,Bool.or_eq_true,Bool.not_eq_true'] at h
  exact h.elim free fun b on => (blocked b safe on).elim

private theorem preserved {k : Slot} {v : Int} (h : preserves q k = true) :
    active q (r.write k v) = active q r := by
  cases q <;> simp [preserves,active] at *
  rw [Ending.eval_eq_on_reads (s := r.write k v) (t := r) _ h]
  intro j ne
  simp [Store.read_write,show j ≠ k by simpa using ne]

private theorem write {k : Slot} {v : Int} (safe : Safe d q c r)
    (h : (!inside d t || (core d c && preserves q k)) = true) :
    Safe d q t (r.write k v) := by
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
  exact h.elim free fun b on => (blocked b.1 safe (by rwa [preserved b.2] at on)).elim

private theorem test {e : Expr} {j : Nat} (safe : Safe d q c r)
    (h : checkOp d q cards c (.test e j) = true) :
    Safe d q (branch c e j r) r := by
  simp only [checkOp,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at h
  rcases h with h | ⟨⟨zone,reads⟩,pass⟩
  · unfold branch
    split <;> first | exact move safe h.1 | exact move safe h.2
  intro on
  have mem : r.read answer ∈ live d c := by simpa [allows,zone] using safe on
  have eq := Ending.eval_eq_on_reads (s := r) (t := [(answer,r.read answer)]) (by simp [Store.read]) reads
  simpa only [branch,← eq] using pass _ mem

private def Miss (cards : List CardSite) (s : State) (a : Action) :=
  ∃ m, ∀ card ∈ cards, card.matches s a m = false

private theorem choose {k : Slot} {os : Array Choice} {i : Nat}
    (src : s.cursor = some c) (miss : Miss cards s (.choose i)) (valid : i < os.size)
    (h : checkOp d q cards c (.menu k os) = true) :
    Safe d q {c with pc := c.pc+1} (s.regs.write k i) := by
  simp only [checkOp,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  rcases h with out | ⟨⟨rfl,keep⟩,all⟩
  · exact free out
  intro on
  rw [preserved keep] at on
  rcases all i (List.mem_range.mpr valid) with ok | ⟨card,m,hit⟩
  · simpa [Store.read_write] using ok
  obtain ⟨mem,no⟩ := miss
  specialize no card m
  simp [pick] at hit
  obtain ⟨⟨⟨⟨⟨pos,act⟩,br⟩,scope⟩,prior⟩,ex⟩ := hit
  rw [CardSite.matches,ex,prior] at no
  simp [Observation.matches,allowsHistory,pos,act,br,scope,src] at no
  exact Bool.noConfusion (on.symm.trans no)

private def Inv (d : Cut) (q : Scope) (s : State) : Prop :=
  (∀ c, s.cursor = some c → Safe d q c s.regs) ∧ ∀ k ∈ s.stack, inside d k = false

private theorem step {o : Op} (src : s.cursor = some c)
    (ok : checkOp d q cards c o = true) (run : execute p s c o a = some u)
    (pre : Inv d q s) (miss : Miss cards s a) : Inv d q u := by
  have safe := pre.1 c src
  apply execute_cases (motive := fun op act v =>
    checkOp d q cards c op = true → Miss cards s act → Inv d q v)
    run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok miss
  all_goals dsimp only
  all_goals intros
  all_goals rename_i passed absent
  all_goals simp [Inv,title,pre.2]
  all_goals try exact ⟨write safe passed,pre.2⟩
  all_goals try exact ⟨move safe passed,pre.2⟩
  · have h := test safe passed
    split <;> simp_all [branch,pre.2]
  · simp [checkOp] at passed
    refine ⟨move safe passed.2,?_,pre.2⟩
    rcases passed.1 with out | ⟨rfl,h⟩
    · exact out
    · exact (blocked h safe rfl).elim
  · have stack := pre.2
    cases hs : s.stack <;> simp [hs] at stack ⊢
    exact ⟨free stack.1,stack.2⟩
  · exact ⟨choose src absent (by assumption) passed,pre.2⟩
  · simp only [checkOp,Bool.or_eq_true,List.any_eq_true] at passed
    rcases passed with ok | ⟨g,m,h⟩
    · exact ⟨move safe ok,pre.2⟩
    obtain ⟨mem,no⟩ := absent
    specialize no g m
    simp [narration] at h
    rw [CardSite.matches,h.2,h.1.2,h.1.1] at no
    simp [Observation.matches,src,allowsHistory] at no

/-- A path avoiding the entrance, with arbitrary choice memory at each
step. Starting at any title also covers saved progress after interrupts. -/
inductive Avoid (p : Program) (cards : List CardSite) : State → State → Prop where
  | refl (s) : Avoid p cards s s
  | cons {s u t a} (run : transition p s a = some u)
      (absent : ∃ m, ∀ card ∈ cards, card.matches s a m = false)
      (tail : Avoid p cards u t) : Avoid p cards s t

private theorem scan_sound {i : Instr} (ok : scan p d q cards = true) (f : p.fetch c = some i) :
    checkOp d q cards c i.op = true := by
  apply GlobalInvariants.checkProgramAt_sound
    (opOk := fun sc pc i => checkOp d q cards ⟨sc,pc⟩ i.op)
    (narOk := fun sc b n => (List.range' b n).all fun j => checkOp d q cards ⟨sc,j⟩ (.nar none)) ok _ f
  exact fun _ _ _ j h l u _ _ => List.all_eq_true.mp h j (by simp; omega)

private theorem fromTitle (entries : p.entries.all (fun e => !inside d ⟨e.scene,0⟩) = true)
    (src : s.cursor = none) (run : transition p s a = some u) : Inv d q u := by
  cases a <;> simp [transition,src,enterTitle] at run
  rename_i i
  cases hit : p.entries[i]? <;> simp [hit,guard] at run
  split at run <;> cases run
  simp [Inv]
  simp [← Array.all_toList] at entries
  exact free (entries _ (Array.mem_of_getElem? hit))

private theorem invariant (entries : p.entries.all (fun e => !inside d ⟨e.scene,0⟩) = true)
    (ok : scan p d q cards = true) (path : Avoid p cards s u) (pre : Inv d q s) :
    Inv d q u := by
  induction path with
  | refl => exact pre
  | @cons s v _ a run miss _ ih =>
    apply ih
    cases cur : s.cursor with
    | none => exact fromTitle entries cur run
    | some c =>
      cases f : p.fetch c with
      | none => simp [transition,cur,f] at run
      | some i => exact step cur (scan_sound ok f) (by simpa [transition,cur,f] using run) pre miss

/-- Without a matching entrance since the last title, the target cannot
match, even with arbitrary choice history and arbitrary title registers. -/
theorem check_sound {target : CardSite} (ok : check p d cards target = true)
    (idle : s.cursor = none) (path : Avoid p cards s u) (act : Action) (mem : Choices) :
    target.matches u act mem = false := by
  simp only [check,Bool.and_eq_true] at ok
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,_⟩,_⟩,on⟩,_⟩,_⟩ := hit
  cases path with
  | refl => simp [idle] at pos
  | cons run _ tail =>
    have post := invariant ok.1.2 ok.2 tail (fromTitle ok.1.2 idle run)
    exact blocked ok.1.1 (post.1 _ pos) on

/- Untrusted reverse slices, indexed by target PC. Start at a physical
menu and follow predecessors up to the controlling choice, recording the
other answer values at its dispatch tests. Span endpoints are inclusive.
The two callers in 418 join at a call into the middle of 1418. -/
private def cuts : List (Cursor × Cut) := [
  (⟨415,587⟩, ⟨[(415,510,587)], [(⟨415,510⟩,[1])]⟩),
  (⟨423,288⟩, ⟨[(423,271,271),(423,276,288)], [(⟨423,271⟩,[0])]⟩),
  (⟨428,280⟩, ⟨[(428,191,280)], [(⟨428,191⟩,[1])]⟩),
  (⟨1418,136⟩, ⟨[(418,180,181),(418,187,187),(418,190,191),(1418,123,136)],
    [(⟨418,180⟩,[1]),(⟨418,187⟩,[0,2]),(⟨418,190⟩,[2])]⟩),
  (⟨2415,58⟩, ⟨[(2415,16,16),(2415,27,58)], [(⟨2415,16⟩,[0])]⟩),
  (⟨4418,493⟩, ⟨[(4418,418,418),(4418,443,490),(4418,492,493)], [(⟨4418,418⟩,[1])]⟩),
  (⟨6423,434⟩, ⟨[(6423,417,417),(6423,422,434)], [(⟨6423,417⟩,[0])]⟩),
  (⟨6426,452⟩, ⟨[(6426,445,447),(6426,449,452)], [(⟨6426,445⟩,[1]),(⟨6426,447⟩,[1])]⟩),
  (⟨6800,1757⟩, ⟨[(6800,1725,1725),(6800,1752,1757)], [(⟨6800,1725⟩,[0])]⟩),
  (⟨6800,4785⟩, ⟨[(6800,4468,4468),(6800,4543,4785)], [(⟨6800,4468⟩,[0])]⟩),
  (⟨7100,96⟩, ⟨[(7100,26,26),(7100,30,96)], [(⟨7100,26⟩,[0])]⟩),
  (⟨7100,939⟩, ⟨[(7100,627,627),(7100,634,939)], [(⟨7100,627⟩,[0])]⟩),
  (⟨7100,1082⟩, ⟨[(7100,940,940),(7100,949,1082)], [(⟨7100,940⟩,[0])]⟩)]

private def isChoice (p : Program) (card : CardSite) : Bool :=
  match card.site.action, p.fetch card.site.cursor with
  | some (.choose i), some ⟨_,.menu _ opts⟩ => i < opts.size
  | _, _ => false

def checkSites (p : Program) (cards targets : List CardSite) : Bool :=
  !targets.isEmpty && !cards.isEmpty && cards.all (isChoice p) && targets.all fun target =>
    ((p.fetch target.site.cursor).any fun i => i.op matches .menu ..) &&
      (cuts.lookup target.site.cursor).any fun cut => check p cut cards target

theorem checkSites_sound {targets : List CardSite} (ok : checkSites p cards targets = true)
    (idle : s.cursor = none) (path : Avoid p cards s u) (act : Action) (mem : Choices) :
    ∀ target ∈ targets, target.matches u act mem = false := by
  intro target m
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 target m
  have cert := (Bool.and_eq_true_iff.mp pass).2
  cases f : cuts.lookup target.site.cursor <;> simp [f] at cert
  exact check_sound cert idle path act mem

/-- A changed declaration must not opt an already certified physical
menu out of the check by changing its kind or adding extra alternatives. -/
def required (targets : List CardSite) :=
  targets.any fun t => (cuts.lookup t.site.cursor).isSome

end Clannad.Verify.SkipCut
