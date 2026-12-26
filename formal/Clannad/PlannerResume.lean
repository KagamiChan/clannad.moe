import Clannad.FormulaTruth

namespace Clannad.Verify.PlannerResume
open EventNecessity

abbrev Field := String × Option String

/-- A final answer requires at least one such pick. A missing answer
requires no pick at any scoped site of that question. Forgetting order
can only make the conjunction easier to satisfy. -/
private def atom (field : Field) : Guide.ConditionFormula :=
  match field.2 with
  | some id => .picked ⟨"",id⟩
  | none => .not (.picked ⟨"",field.1⟩)

def cards (p : Program) (c : Catalog) (fields : Array Field) : List CardSite :=
  fields.toList.flatMap fun (key,value) =>
    (sitesFor c (value.getD key)).toList.flatMap fun z =>
      if value.isSome then [z] else
      match (p.fetch z.site.cursor).map Instr.op with
      | some (.menu _ opts) => (List.range opts.size).map fun i =>
          {z with site := {z.site with action := some (.choose i)}}
      | _ => []

private def before (z : CardSite) : CardSite :=
  {z with site := {cursor := z.site.cursor, scope := z.site.scope}}

private def query (p : Program) (c : Catalog) (start : String) (fields : Array Field) :=
  let goals := (sitesFor c start).toList.map fun z => (before z,false)
  -- Precision hints only. Closing the table checks every instruction.
  let keys := goals.flatMap fun (z,_) => match z.site.cursor.scene with
    | 415 => [1]
    | 422 => [301]
    | 2505 => [224]
    | _ => []
  let q := FormulaTruth.query c (.all (fields.map atom)) goals keys
  {q with cards := cards p c fields}

def excludes (p : Program) (g : Solver.Graph) (c : Catalog) (start : String) (fields : Array Field) :=
  !(sitesFor c start).isEmpty &&
  (cards p c fields).all (fun z => z.prior.isNone && z.excludedChoices.isEmpty) &&
  FormulaTruth.check p g (query p c start fields)

def Seen (zs : List CardSite) (xs : History) (id : String) :=
  ∃ u i, (u,i) ∈ xs ∧ ∃ z ∈ zs, z.id = id ∧ z.site.action = some (.choose i) ∧
    z.site.matches u (.choose i) = true

private def Tracks (zs : List CardSite) (xs : History) (h : FormulaEvents) :=
  ∀ id, (id ∈ h.current.picked ↔ Seen zs xs id) ∧
    (id ∈ h.saved.picked → Seen zs xs id) ∧ (id ∈ h.loaded.picked → Seen zs xs id)

private theorem collect (zs : List CardSite) (s : State) (a : Action) (m : Choices)
    (h : FormulaEvents) (id : String) :
    let t := FormulaTruth.collect zs s a m h
    t.saved = h.saved ∧ t.loaded = h.loaded ∧ (id ∈ t.current.picked ↔
      id ∈ h.current.picked ∨ ∃ z ∈ zs, z.id = id ∧ z.matches s a m = true ∧
        ∃ i, z.site.action = some (.choose i)) := by
  unfold FormulaTruth.collect
  induction zs generalizing h with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons]
    by_cases hit : z.matches s a m
    · rw [if_pos hit]
      specialize ih (h.record z)
      cases op : z.site.action with
      | none => simpa [FormulaEvents.record,op,hit] using ih
      | some act => cases act <;> simpa [FormulaEvents.record,op,hit,or_assoc,or_left_comm] using ih
    · simpa [hit] using ih h

private theorem picked (zs : List CardSite) (plain : ∀ z ∈ zs, z.prior = none ∧ z.excludedChoices = #[])
    (s : State) (a : Action) (m : Choices) (id : String) :
    (∃ z ∈ zs, z.id = id ∧ z.matches s a m = true ∧ ∃ i, z.site.action = some (.choose i)) ↔
    ∃ i, a = .choose i ∧ ∃ z ∈ zs, z.id = id ∧ z.site.action = some (.choose i) ∧
      z.site.matches s (.choose i) = true := by
  constructor
  · rintro ⟨z,hz,rfl,h,i,act⟩
    have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have eq : Action.choose i = a := by
      simpa [act] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1).2
    exact ⟨i,eq.symm,z,hz,rfl,act,eq.symm ▸ hit⟩
  · rintro ⟨i,rfl,z,hz,rfl,act,hit⟩
    exact ⟨z,hz,rfl,by rw [CardSite.matches,(plain z hz).1,(plain z hz).2]; simp [hit,allowsHistory],i,act⟩

private theorem transfer {zs : List CardSite} {xs : History} {h : FormulaEvents}
    (tr : Tracks zs xs h) (b : Bool) : Tracks zs xs (h.transfer b) := by
  intro id
  obtain ⟨x,y,z⟩ := tr id
  cases b
  · exact ⟨x,y,y⟩
  · exact ⟨x,x.mp,z⟩

private theorem cons (zs : List CardSite) (xs : History) (id : String) (u : State) (i : Nat) :
    Seen zs ((u,i)::xs) id ↔ Seen zs xs id ∨ ∃ z ∈ zs, z.id = id ∧
      z.site.action = some (.choose i) ∧ z.site.matches u (.choose i) = true := by
  constructor
  · rintro ⟨v,j,mem,h⟩
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact .inr h
    · exact .inl ⟨_,_,old,h⟩
  · rintro (⟨v,j,mem,h⟩|h)
    · exact ⟨v,j,.tail _ mem,h⟩
    · exact ⟨u,i,.head _,h⟩

private theorem projection {p : Program} {zs : List CardSite} {xs : History} {s : State}
    (plain : ∀ z ∈ zs, z.prior = none ∧ z.excludedChoices = #[])
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s) :
    ∃ m h, FormulaTruth.Run p zs s m h ∧ Tracks zs xs h := by
  induction run with
  | nil => exact ⟨_,_,.start _ entry names r {} {},by simp [Tracks,FormulaEvents.onEnter,Seen]⟩
  | @snoc ys u v a _ hi step stay ih =>
    obtain ⟨m,h,path,tr⟩ := ih
    refine ⟨_,_,.step path hi step stay,?_⟩
    have next : Tracks zs (match a with | .choose i => (u,i)::ys | _ => ys)
        (FormulaTruth.collect zs u a m h) := by
      intro id
      obtain ⟨x,y,z⟩ := tr id
      obtain ⟨sv,ld,cur⟩ := collect zs u a m h id
      rw [sv,ld,cur,x,picked zs plain]
      cases a <;> simp only [reduceCtorEq, false_and, exists_const, or_false] <;> try exact ⟨trivial,y,z⟩
      simp [cons]
      exact ⟨fun h => .inl (y h),fun h => .inl (z h)⟩
    unfold FormulaTruth.update
    cases a <;> try exact next
    cases u.cursor <;> try exact next
    rename_i pos
    cases h₁ : schoolTransfer p pos true <;> cases h₂ : schoolTransfer p pos false <;>
      simp only [h₁,h₂,Bool.false_eq_true,↓reduceIte] <;>
      first | exact next | exact transfer next true | exact transfer next false | exact transfer (transfer next true) false

/-- The scope is checked on arrival, before observing the start card.
Only current-run answers are needed. The proof therefore excludes every
combination of orbs, clears, saved history, names and initial G values. -/
theorem excludes_sound {p : Program} {g : Solver.Graph} {c : Catalog} {start : String}
    {fields : Array Field} (ok : excludes p g c start fields)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    {xs : History} {s : State}
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    {z : CardSite} (mem : z ∈ sitesFor c start) {a : Action} (hit : z.site.matches s a) :
    ¬ ∀ f ∈ fields, match f.2 with
      | some value => Seen (cards p c fields) xs value
      | none => ¬Seen (cards p c fields) xs f.1 := by
  intro agree
  simp only [excludes,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none,Array.isEmpty_iff] at ok
  obtain ⟨m,h,path,tr⟩ := projection ok.1.2 entry r names run
  have atStart : (before z).site.matches s .advance := by
    simp only [Observation.matches,Bool.and_eq_true] at hit
    simp [before,Observation.matches,hit.1.1.1.1,hit.2]
  have no := FormulaTruth.check_sound ok.2 path (z := before z) (b := false)
    (List.mem_map.mpr ⟨z,by simpa using mem,rfl⟩) atStart
  let ev : FormulaEvents := {h with regs := s.regs.filter (·.1.bank == .g)}
  have eq : evalFormula ev (.all (fields.map atom)) = false := by
    have empty : (cards p c fields).filter (fun _ => false) = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp)
    simpa [empty,query,FormulaTruth.query,before,Observation.order,FormulaTruth.earlier,FormulaTruth.collect,ev] using no
  apply Bool.eq_false_iff.mp eq
  rw [evalFormula]
  apply Array.all_eq_true'.mpr
  intro t _
  obtain ⟨f,hf,ht⟩ := Array.mem_map.mp t.property
  change evalFormula ev t.val = true
  rw [← ht]
  specialize agree f hf
  cases val : f.2 with
  | some id =>
    rw [val] at agree
    simp [atom,val,evalFormula,ev]
    exact .inl ((tr id).1.mpr agree)
  | none =>
    rw [val] at agree
    simp [atom,val,evalFormula,ev]
    exact ⟨Bool.eq_false_iff.mpr (mt (tr f.1).1.mp agree),Bool.eq_false_iff.mpr (mt (tr f.1).2.2 agree)⟩

end Clannad.Verify.PlannerResume
