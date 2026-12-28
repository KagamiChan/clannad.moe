import Clannad.AchievementCard
import Clannad.Persistent

namespace Clannad.Verify.AchievementRoute
open GlobalInvariants

/-! The two nonlocal Steam targets have conditional grants. Track the
achievement bit through automatic steps, including nested calls. Split
unknown guards both ways and protect the facts used to prune paths. -/

private abbrev Facts := List (Expr × Bool)
private def Valid (xs : Facts) (r : Store) :=
  ∀ x ∈ xs, (x.1.eval r != 0) = x.2

private def safe (xs : Facts) (k : Slot) :=
  xs.all fun x => Ending.readsOnly (· != k) x.1

private theorem keep {xs : Facts} {r : Store} {k : Slot} (ok : safe xs k = true)
    (h : Valid xs r) (n : Int) : Valid xs (r.write k n) := by
  intro x m
  rw [Ending.eval_eq_on_reads (t := r) _ (List.all_eq_true.mp ok x m),h x m]
  intro j ne
  simp [Store.read_write,show j ≠ k by simpa using ne]

private def fresh (k : Slot) := Expr.bin .eq (.read k) (.lit 0)

private def walk (p : Program) (k : Slot) (xs : Facts) (stops : List Cursor)
    (out : Int) : Nat → Cursor → List Cursor → Int → Bool
  | 0, _, _, _ => false
  | fuel+1, c, stack, v =>
    if stack.isEmpty && stops.contains c then v == out else
    (p.fetch c).any fun i =>
      let go := walk p k xs stops out fuel
      let next := {c with pc := c.pc+1}
      match i.op with
      | .nar .. | .event .. => go next stack v
      | .go j => go {c with pc := j} stack v
      | .call sc j => go ⟨sc,j⟩ (next::stack) v
      | .ret => match stack with
        | [] => false
        | d::ds => go d ds v
      | .set j e => safe xs j &&
          (if j == k then e == .lit 1 && go next stack 1 else go next stack v)
      | .test e j =>
        let known := (fresh k,v == 0)::xs
        (known.contains (e,false) || go next stack v) &&
          (known.contains (e,true) || go {c with pc := j} stack v)
      | _ => false

private theorem walk_sound {p : Program} {k : Slot} {xs : Facts} {stops : List Cursor}
    {out v : Int} {fuel : Nat} {c : Cursor} {stack : List Cursor} {s : State}
    (ok : walk p k xs stops out fuel c stack v = true) (cur : s.cursor = some c)
    (valid : Valid xs s.regs) (bit : s.regs.read k = v)
    {base : List Cursor} (stk : s.stack = stack ++ base) :
    ∃ n t d, replay p s (List.replicate n .advance) = some t ∧
      t.stack = base ∧ d ∈ stops ∧ t.cursor = some d ∧ t.regs.read k = out := by
  induction fuel generalizing c stack s v with
  | zero => contradiction
  | succ fuel ih =>
    simp only [walk] at ok
    split at ok
    · rename_i stop
      simp at stop ok
      exact ⟨0,s,c,rfl,by simpa [stop.1] using stk,stop.2,cur,bit.trans ok⟩
    cases f : p.fetch c <;> simp only [f,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i i
    have pass := ok
    suffices ∃ t j ds w, transition p s .advance = some t ∧ t.cursor = some j ∧
        t.stack = ds ++ base ∧ Valid xs t.regs ∧ t.regs.read k = w ∧
        walk p k xs stops out fuel j ds w = true by
      obtain ⟨t,j,ds,w,step,pos,st,h,b,go⟩ := this
      obtain ⟨n,u,d,run,rest⟩ := ih go pos h b st
      exact ⟨n+1,u,d,by simp [List.replicate_succ,replay,step,run],rest⟩
    cases op : i.op <;> simp only [op,Bool.and_eq_true,Bool.or_eq_true] at pass <;> try contradiction
    all_goals simp only [transition,cur,f,Option.bind_eq_bind,Option.some_bind,op,execute,
      Option.pure_def,Option.some.injEq]
    all_goals try exact ⟨_,_,stack,v,rfl,rfl,stk,valid,bit,pass⟩
    case call => exact ⟨_,_,_::stack,v,rfl,rfl,by simp [stk],valid,bit,pass⟩
    case ret =>
      cases stack with
      | nil => contradiction
      | cons d ds =>
        simp only [stk,List.cons_append,Option.pure_def,Option.some.injEq]
        exact ⟨_,_,ds,v,rfl,rfl,rfl,valid,bit,pass⟩
    case set j e =>
      obtain ⟨safe,h⟩ := pass
      split at h
      · rename_i eq
        simp at eq h
        obtain ⟨rfl,go⟩ := h
        subst j
        exact ⟨_,_,stack,1,rfl,rfl,stk,keep safe valid 1,by simp [Store.read_write,Expr.eval],go⟩
      · rename_i ne
        exact ⟨_,_,stack,v,rfl,rfl,stk,keep safe valid _,by simp [Store.read_write,(Ne.symm (by simpa using ne : j ≠ k)),bit],h⟩
    case test e j =>
      have facts : Valid ((fresh k,v == 0)::xs) s.regs := by
        intro x m
        rcases List.mem_cons.mp m with rfl | mem
        · by_cases hv : v = 0 <;> simp [fresh,Expr.eval,bit,truth,hv]
        exact valid x mem
      split <;> rename_i h
      · refine ⟨_,_,stack,v,rfl,rfl,stk,valid,bit,pass.1.resolve_left ?_⟩
        intro m
        have bad := facts (e,false) (by simpa using m)
        simp [h] at bad
      · refine ⟨_,_,stack,v,rfl,rfl,stk,valid,bit,pass.2.resolve_left ?_⟩
        intro m
        have bad := facts (e,true) (by simpa using m)
        exact h bad

private def threshold := Expr.bin .le (.lit 64) (.read ⟨.f,1123⟩)
private def comboStop (hit : Bool) : Cursor := ⟨2511,if hit then 436 else 437⟩
private def completion : CardSite :=
  {id := "", site := {cursor := comboStop true, action := some .advance}}

private def attempt : CardSite := {id := "",site := {cursor := ⟨2511,433⟩}}

private def dominates (p : Program) (lo : Nat) (cards : List CardSite) :=
  SkipCut.check p ⟨[(2511,lo,436)],[]⟩ cards completion

private def oldBits : List Int := [0,1]

private theorem old_mem {p : Program} {s : State} {names : NameMode} {k : Slot}
    (mono : checkMonotone p = true) (reach : Reachable p {names} s)
    (bit : isMonotoneSlot k = true) : s.regs.read k ∈ oldBits := by
  simpa [oldBits] using (checkMonotone_sound mono).2 names reach k bit

/-- 2511:256 starts the attempt. The persistent point is the successful
completion, after the nested helper has returned. Other callers of the
same helper need not have started this attempt. -/
def checkCombo (p : Program) (cards : Array CardSite) (writes : Array Observation) :=
  cards.map (·.site) == #[{cursor := ⟨2511,256⟩}] &&
  writes == #[completion.site] &&
  (p.fetch ⟨2511,434⟩).map Instr.op == some (.call 9071 84) &&
  (p.fetch (comboStop true)).map Instr.op == some (.set ⟨.g,23⟩ (.lit 1)) &&
  (p.fetch ⟨2511,435⟩).map Instr.op == some (.test threshold 437) &&
  dominates p 257 cards.toList && dominates p 434 [attempt] &&
  oldBits.all fun v => [true,false].all fun hit =>
    walk p ⟨.g,118⟩ [(threshold,hit)] [comboStop hit] (if hit then 1 else v)
      32 ⟨2511,433⟩ [] v

variable {p : Program} {cards : Array CardSite} {writes : Array Observation}
  {s t : State} {names : NameMode}

/-- The April 14 entry calls the prologue before setting the date. Follow
both fresh and repeat plays through the return to the date card. -/
def checkPrologue (p : Program) (cards : Array CardSite) (id : String) :=
  decide (cards = #[{id,site := {cursor := ⟨414,4⟩}}]) &&
  (p.fetch ⟨414,1⟩).map Instr.op == some (.call 6900 0) &&
  oldBits.all fun v => walk p ⟨.g,101⟩ [] [⟨414,4⟩] 1 40 ⟨414,1⟩ [] v

theorem prologue_sound {id : String} (ok : checkPrologue p cards id = true)
    (mono : checkMonotone p = true) (reach : Reachable p {names} s)
    (pos : s.cursor = some ⟨414,1⟩) :
    ∃ n t, replay p s (List.replicate n .advance) = some t ∧ t.stack = s.stack ∧
      (∃ z ∈ cards, z.id = id ∧ t.cursor = some z.site.cursor) ∧ t.regs.read ⟨.g,101⟩ = 1 := by
  simp only [checkPrologue,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bits := old_mem (k := ⟨.g,101⟩) mono reach (by decide)
  obtain ⟨n,t,d,run,stk,mem,cur,bit⟩ := walk_sound (List.all_eq_true.mp ok.2 _ bits) pos (by simp [Valid]) rfl (base := s.stack) rfl
  exact ⟨n,t,run,stk,by simp [ok.1.1,cur,List.mem_singleton.mp mem],bit⟩

theorem combo_prior (ok : checkCombo p cards writes = true)
    (idle : s.cursor = none) (path : SkipCut.Avoid p cards.toList s t ∨ SkipCut.Avoid p [attempt] s t) :
    t.cursor ≠ some ⟨2511,436⟩ := by
  simp only [checkCombo,Bool.and_eq_true] at ok
  intro pos
  have h : completion.matches t .advance {} = false := by
    rcases path with start | helper
    · exact SkipCut.check_sound ok.1.1.2 idle start .advance {}
    · exact SkipCut.check_sound ok.1.2 idle helper .advance {}
  simp [CardSite.matches,Observation.matches,completion,comboStop,pos,allowsHistory] at h

theorem combo_sound (ok : checkCombo p cards writes = true) (mono : checkMonotone p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some ⟨2511,433⟩) :
    let hit := decide (64 ≤ s.regs.read ⟨.f,1123⟩)
    ∃ n t, replay p s (List.replicate n .advance) = some t ∧ t.stack = s.stack ∧
      t.cursor = some (comboStop hit) ∧
      t.regs.read ⟨.g,118⟩ = (if hit then 1 else s.regs.read ⟨.g,118⟩) ∧
      (hit → ∃ u, transition p t .advance = some u ∧ u.regs.read ⟨.g,23⟩ = 1) := by
  let hit := decide (64 ≤ s.regs.read ⟨.f,1123⟩)
  simp only [checkCombo,Bool.and_eq_true,beq_iff_eq] at ok
  have bits := old_mem (k := ⟨.g,118⟩) mono reach (by decide)
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ bits) hit (by cases hit <;> simp)
  have h : Valid [(threshold,hit)] s.regs := by
    intro x m
    obtain rfl := List.mem_singleton.mp m
    by_cases good : 64 ≤ s.regs.read ⟨.f,1123⟩ <;> simp [threshold,Expr.eval,truth,hit,good]
  obtain ⟨n,t,d,run,stk,mem,cur,bit⟩ := walk_sound pass pos h rfl (base := s.stack) rfl
  rw [List.mem_singleton.mp mem] at cur
  refine ⟨n,t,run,stk,cur,bit,?_⟩
  intro yes
  rw [show hit = true from yes] at cur
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp ok.1.1.1.1.2
  simp [transition,cur,f,op,execute,Store.read_write,Expr.eval]

private def eqF (i v : Nat) := Expr.bin .eq (.read ⟨.f,i⟩) (.lit v)
private def menu (late : Bool) : Cursor := ⟨422,if late then 322 else 252⟩
private def answer : Slot := ⟨.f,1089⟩
private def jet : Slot := ⟨.g,121⟩

private def choice (late : Bool) : CardSite :=
  {id := "", site := {cursor := menu late, action := some (.choose 1)}}

private def jetCut : SkipCut.Cut :=
  ⟨[(422,323,323),(422,326,361)],[(⟨422,323⟩,[0])]⟩

private def jetCards : Array CardSite :=
  let common := (eqF 410 1,false)
  let variant := fun b => {choice true with site := {(choice true).site with
    scope := requireGuard (some (eqF 128 1,b)) common}}
  #[{choice false with site := {(choice false).site with scope := some common}},
    variant false,variant true]

private def cases805 (three : Bool) : Facts :=
  if three then [(eqF 805 0,false),(eqF 805 1,false),(eqF 805 2,false),(eqF 805 3,true)]
  else [(eqF 805 3,false)]

private def branchFacts (late : Bool) (i : Nat) (three : Bool) : Facts :=
  (eqF 1089 0,i == 0)::(eqF 1089 1,i == 1)::(if late then cases805 three else [])

private def exits (late : Bool) : List Cursor :=
  (if late then [371,409] else [320,507,528]).map (Cursor.mk 422)

private def earned (late : Bool) (i : Nat) (three : Bool) := late && i == 1 && three

private def dispatch (p : Program) (late : Bool) :=
  let c := menu late
  (p.fetch c).any fun ins => match ins.op with
    | .menu k os => k == answer && os.size == 2 &&
      [0,1].all fun i => oldBits.all fun v => [true,false].all fun three =>
        walk p jet (branchFacts late i three) (exits late) (if earned late i three then 1 else v)
          96 {c with pc := c.pc+1} [] v
    | _ => false

def checkJet (p : Program) (cards : Array CardSite) :=
  decide (cards.map (fun z => {z with id := ""}) = jetCards) &&
  SkipCut.check p jetCut [choice true] {id := "",site := {cursor := ⟨422,361⟩}} &&
  dispatch p false && dispatch p true

/-- The later physical answer is necessary for reaching the grant. -/
theorem jet_prior (ok : checkJet p cards = true)
    (idle : s.cursor = none) (path : SkipCut.Avoid p [choice true] s t) :
    t.cursor ≠ some ⟨422,361⟩ := by
  simp only [checkJet,Bool.and_eq_true] at ok
  intro pos
  have h := SkipCut.check_sound ok.1.1.2 idle path .advance {}
  simp [CardSite.matches,Observation.matches,pos,allowsHistory] at h

private theorem valid_answer (late : Bool) (r : Store) (i : Nat) :
    Valid (branchFacts late i (r.read ⟨.f,805⟩ == 3)) (r.write answer i) := by
  intro x m
  simp only [branchFacts,List.mem_cons] at m
  rcases m with rfl | rfl | m
  · by_cases h : i = 0 <;> simp [eqF,Expr.eval,Store.read_write,answer,truth,h] <;> split <;> simp_all <;> omega
  · by_cases h : i = 1 <;> simp [eqF,Expr.eval,Store.read_write,answer,truth,h] <;> split <;> simp_all <;> omega
  cases late <;> simp only [Bool.false_eq_true,if_false,if_true,List.not_mem_nil] at m
  by_cases h : r.read ⟨.f,805⟩ = 3
  · simp [cases805,h] at m
    rcases m with rfl | rfl | rfl | rfl <;> simp [eqF,Expr.eval,Store.read_write,answer,truth,h]
  · simp [cases805,h] at m
    subst x
    simp [eqF,Expr.eval,Store.read_write,answer,truth,h]

/-- Both answers at both menus, with no bound on the input counter.
The early answer can affect later play but cannot itself earn the bit. -/
theorem jet_sound (ok : checkJet p cards = true) (mono : checkMonotone p = true)
    (reach : Reachable p {names} s) {late : Bool} (pos : s.cursor = some (menu late))
    {i : Nat} (legal : i < 2) :
    ∃ n t d, replay p s (.choose i :: List.replicate n .advance) = some t ∧
      t.stack = s.stack ∧ d ∈ exits late ∧ t.cursor = some d ∧
      t.regs.read jet = (if late && i == 1 && s.regs.read ⟨.f,805⟩ == 3 then 1 else s.regs.read jet) := by
  simp only [checkJet,Bool.and_eq_true] at ok
  have h : dispatch p late = true := by cases late; exact ok.1.2; exact ok.2
  cases f : p.fetch (menu late) <;> simp only [dispatch,f,Option.any_none,Option.any_some] at h <;> try contradiction
  rename_i ins
  cases op : ins.op <;> simp only [op,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h <;> try contradiction
  rename_i k os
  obtain ⟨⟨rfl,size⟩,all⟩ := h
  let c := menu late
  let u := {s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write answer i}
  have step : transition p s (.choose i) = some u := by
    simp [transition,pos,f,op,execute,guard,size,legal,u,c]
  have bits := old_mem (k := jet) mono reach (by decide)
  have pass := all i (by simp; omega) _ bits (s.regs.read ⟨.f,805⟩ == 3) (by cases (s.regs.read ⟨.f,805⟩ == 3) <;> simp)
  obtain ⟨n,t,d,run,result⟩ := walk_sound (s := u) pass rfl (valid_answer late s.regs i)
    (by simp [u,Store.read_write,answer,jet]) (base := s.stack) rfl
  exact ⟨n,t,d,by simp [replay,step,run],result⟩

/-- The guide scopes split on F128, covering the whole public-route
scope at the later menu without changing the required answer. -/
theorem jet_binding (ok : checkJet p cards = true) (m : Choices) (i : Nat) :
    cards.any (·.matches s (.choose i) m) =
      ((s.cursor == some (menu false) || s.cursor == some (menu true)) &&
        i == 1 && s.regs.read ⟨.f,410⟩ != 1) := by
  simp only [checkJet,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq : cards.any (·.matches s (.choose i) m) =
      (cards.map (fun z => {z with id := ""})).any (·.matches s (.choose i) m) := by
    apply Bool.eq_iff_iff.mpr
    rw [Array.any_eq_true',Array.any_eq_true']
    constructor
    · rintro ⟨z,mem,h⟩
      exact ⟨_,Array.mem_map.mpr ⟨z,mem,rfl⟩,h⟩
    · rintro ⟨z,mem,h⟩
      obtain ⟨a,ha,rfl⟩ := Array.mem_map.mp mem
      exact ⟨a,ha,h⟩
  rw [eq,ok.1.1.1]
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true']
  by_cases a : s.regs.read ⟨.f,410⟩ = 1 <;> by_cases b : s.regs.read ⟨.f,128⟩ = 1 <;>
    simp [Array.any_eq_true',jetCards,choice,requireGuard,CardSite.matches,
      Observation.matches,allowsHistory,eqF,Expr.eval,truth,a,b]
  all_goals rw [or_and_right,eq_comm (a := i)]

end Clannad.Verify.AchievementRoute
