import Steam.Catalog
import Steam.Reduction

/-! Compare the actual decoded cards with every choice in the same quotient
as VM verification. Guide history is carried independently of VM registers. -/

namespace Steam.Catalog
open Clannad Reduction

abbrev Position := String × Nat

inductive Matches (c : Catalog) (rows : Rows) (post : Post) : Position → Store → Prop where
  | exit {id i s}
      (card : c.nodes[id]? = some .terminal)
      (bound : i < rows.size) (site : rows[i].site = id)
      (leaf : rows[i].children.size = 0) (ok : (post i id).eval s = true) :
      Matches c rows post (id,i) s
  | menu {id i s k opts points}
      (card : c.nodes[id]? = some (.menu k opts points))
      (bound : i < rows.size) (site : rows[i].site = id)
      (arity : rows[i].children.size = opts.size) (scores : points.size = opts.size)
      (nonempty : 0 < opts.size)
      (all : ∀ j : Fin opts.size, Matches c rows post
        (opts[j],rows[i].children[j.val]'(by rw [arity]; exact j.isLt))
        (select s k j.val (points[j.val]'(by rw [scores]; exact j.isLt)))) :
      Matches c rows post (id,i) s
  | gate {id i s t yes no}
      (card : c.nodes[id]? = some (.gate t yes no))
      (next : Matches c rows post (if t.eval s != 0 then yes else no,i) s) :
      Matches c rows post (id,i) s

private abbrev Cert (P : Store → Prop) := { f : Formula // ∀ s, f.eval s = true → P s }

private structure Memo (c : Catalog) (rows : Rows) (post : Post) where
  formulas : Formula.Cache := {}
  states : Std.DHashMap Position (fun p => Cert (Matches c rows post p)) := {}

variable {c : Catalog} {rows : Rows} {post : Post}

private abbrev Compute (c : Catalog) (rows : Rows) (post : Post) := StateM (Memo c rows post)

private def liftF (a : StateM Formula.Cache α) : Compute c rows post α :=
  fun m => let (x,f) := a m.formulas; (x,{m with formulas := f})

private def reject {P : Store → Prop} : Cert P :=
  ⟨.lit false, by simp [Formula.eval]⟩

private def adjust (n : Int) (f : Formula) : Compute c rows post
    (Formula.Certified fun s => f.eval (addPoints s n)) := do
  if h : n = 0 then
    return ⟨f, by simp [addPoints,h]⟩
  else
    let a ← liftF (Formula.rewrite score (.bin .add (.read score) (.lit n)) f)
    return ⟨a.val, by simp [a.property,addPoints,h,Expr.eval]⟩

private def choices {n : Nat} (k : Slot) (points : Fin n → Int) (P : Fin n → Store → Prop)
    (child : ∀ j : Fin n, Compute c rows post (Cert (P j))) (js : List (Fin n)) :
    Compute c rows post (Cert fun s => ∀ j ∈ js, P j (select s k j.val (points j))) := do
  match js with
  | [] => return ⟨.lit true, by simp⟩
  | j :: rest =>
    let a ← child j
    let b ← adjust (points j) a.val
    let d ← liftF (Formula.rewrite k (.lit (j.val + 1)) b.val)
    let tail ← choices k points P child rest
    let out ← liftF (Formula.join none d.val tail.val)
    return ⟨out.val, by
      intro s h i hi
      simp only [out.property, Formula.combine, Bool.and_eq_true, d.property, b.property, Expr.eval] at h
      exact (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ a.property _ h.1)
        (fun mem => tail.property s h.2 _ mem)⟩

private abbrev Result (c : Catalog) (rows : Rows) (post : Post) (p : Position) :=
  Cert (Matches c rows post p)

private def calculate (c : Catalog) (rows : Rows) (post : Post)
    (recall : ∀ p, Compute c rows post (Result c rows post p)) (p : Position) :
    Compute c rows post (Result c rows post p) := do
  let (id,i) := p
  match card : c.nodes[id]? with
  | none => return reject
  | some .terminal =>
    if b : i < rows.size then
      if ok : rows[i].site = id ∧ rows[i].children.size = 0 then
        return ⟨post i id, fun _ pass => .exit card b ok.1 ok.2 pass⟩
    return reject
  | some (.menu k opts points) =>
    if b : i < rows.size then
      if ok : rows[i].site = id ∧ rows[i].children.size = opts.size ∧ points.size = opts.size ∧ 0 < opts.size then
        let child := fun j : Fin opts.size =>
          (opts[j],rows[i].children[j.val]'(by rw [ok.2.1]; exact j.isLt))
        let pts := fun j : Fin opts.size => points[j.val]'(by rw [ok.2.2.1]; exact j.isLt)
        let r ← choices k pts (fun j => Matches c rows post (child j))
          (fun j => recall (child j)) (List.finRange opts.size)
        return ⟨r.val, fun s pass => .menu card b ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
          (fun j => r.property s pass j
            (List.mem_iff_getElem.mpr ⟨j.val, by simp, by simp [Fin.ext_iff]⟩))⟩
    return reject
  | some (.gate t yes no) =>
    let a ← recall (yes,i)
    let b ← recall (no,i)
    let out ← liftF (Formula.join (some t) a.val b.val)
    return ⟨out.val, by
      intro s pass
      apply Matches.gate card
      split <;> rename_i h <;> simp only [out.property,Formula.combine,h,if_true,if_false] at pass
      · exact a.property s pass
      · exact b.property s (by simpa using pass)⟩

private def solve (c : Catalog) (rows : Rows) (post : Post) (fuel : Nat) (p : Position) :
    Compute c rows post (Result c rows post p) := do
  match fuel with
  | 0 => return reject
  | fuel + 1 =>
    if let some r := (← get).states.get? p then return r
    let r ← calculate c rows post (solve c rows post fuel) p
    modify fun m => {m with states := m.states.insert p r}
    return r

def Covers (c : Catalog) (rows : Rows) (post : Post) (entry : String) (root : Nat) (s : Store) :=
  ∃ id, c.entries[entry]? = some id ∧ Matches c rows post (id,root) s

def prerequisite (c : Catalog) (rows : Rows) (post : Post) (entry : String) (root : Nat) :
    { f : Formula // ∀ s, f.eval s = true → Covers c rows post entry root s } :=
  match h : c.entries[entry]? with
  | none => reject
  | some id =>
    let r := (solve c rows post (c.nodes.size + 1) (id,root)).run' {}
    ⟨r.val, fun s pass => ⟨id, h, r.property s pass⟩⟩

def checkReduction (c : Catalog) (rows : Rows) (entry : String) (root : Nat) (s : Store)
    (post : Post := unrestricted) : Bool :=
  ((Formula.evaluate s (c.prerequisite rows post entry root).val).run' {}).val

theorem checkReduction_sound {entry root s}
    (ok : c.checkReduction rows entry root s post = true) : Covers c rows post entry root s :=
  (c.prerequisite rows post entry root).property s (((Formula.evaluate s _).run' {}).property.trans ok)

open Lean

def reductionInputs (c : Catalog) (bundle : Json) (entries : List (String × Nat))
    (clears : List Nat) : Except String (Rows × Json) := do
  unless c.validClears clears do throw "Unknown catalog clear register"
  let chapters := (entries.map Prod.fst).eraseDups
  unless c.entries.size == chapters.length && chapters.all c.entries.contains do
    throw "Wrong catalog chapters"
  let roots ← bundle.getObjVal? "roots"
  unless (← roots.getObj?).size == entries.length do throw "Wrong catalog root count"
  for (scene,h) in entries do
    let _ ← (← roots.getObjVal? s!"{scene}/{h}").getNat?
  return (← fromJson? (← bundle.getObjVal? "rows"), roots)

/-- A guide path to the named ending that omits a particular answer. -/
inductive Avoids (c : Catalog) (goal : String) (pick : Required.Pick) : String → Store → Prop where
  | done {s} (card : c.nodes[goal]? = some .terminal) : Avoids c goal pick goal s
  | gate {id s t yes no}
      (card : c.nodes[id]? = some (.gate t yes no))
      (tail : Avoids c goal pick (if t.eval s != 0 then yes else no) s) :
      Avoids c goal pick id s
  | menu {id s k opts points j}
      (card : c.nodes[id]? = some (.menu k opts points))
      (valid : j < opts.size) (scored : j < points.size) (other : (id,j) ≠ pick)
      (tail : Avoids c goal pick opts[j] (select s k j points[j])) :
      Avoids c goal pick id s

theorem Matches.avoids {id i s goal pick}
    (m : Matches c rows post (id,i) s) (path : Avoids c goal pick id s) :
    Required.Avoids rows goal pick i := by
  induction path generalizing i
  case menu card valid _ other _ ih =>
    cases m with
    | exit h | gate h => simp [card] at h
    | menu h b site arity _ _ all =>
      simp [card] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact .step b (arity.symm ▸ valid) (by rwa [site]) (ih (all ⟨_,valid⟩))
  case done card =>
    cases m with
    | exit _ b site leaf => exact .done b site leaf
    | gate h | menu h => simp [card] at h
  case gate card _ ih =>
    cases m with
    | exit h | menu h => simp [card] at h
    | gate h next =>
      simp [card] at h
      exact ih (by simpa only [h.1,h.2.1,h.2.2] using next)

theorem required_sound {entry root id s goal pick}
    (checked : c.checkReduction rows entry root s post = true)
    (start : c.entries[entry]? = some id)
    (must : Required.check rows root goal pick = true) :
    ¬ Avoids c goal pick id s := by
  obtain ⟨dst,bound,all⟩ := checkReduction_sound checked
  have eq := Option.some.inj (start.symm.trans bound)
  exact fun path => Required.check_sound must (all.avoids (eq ▸ path))

theorem Matches.realize {q s goal pick}
    (m : Matches c rows post q s) (path : Required.Avoids rows goal pick q.2) :
    Avoids c goal pick q.1 s := by
  induction m with
  | exit card bound site leaf =>
    dsimp only at path
    cases path with
    | done _ hit _ => rw [← hit, site]; exact .done card
    | step _ option => simp [leaf] at option
  | gate card _ ih => exact .gate card (ih path)
  | menu card bound site arity scores positive _ ih =>
    dsimp only at path
    cases path with
    | done _ _ leaf => omega
    | @step _ j _ option other rest =>
      have valid := arity ▸ option
      exact .menu card valid (by omega) (by rwa [← site]) (ih ⟨j,valid⟩ rest)

theorem optional_sound {entry root id s goal pick}
    (checked : c.checkReduction rows entry root s post = true)
    (start : c.entries[entry]? = some id)
    (alt : Required.optional rows root goal pick = true) :
    Avoids c goal pick id s := by
  obtain ⟨dst,bound,all⟩ := checkReduction_sound checked
  have eq := Option.some.inj (start.symm.trans bound)
  exact eq.symm ▸ all.realize (Required.optional_sound alt)

end Steam.Catalog
