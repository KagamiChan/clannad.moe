import Clannad.EndingInvariant

namespace Clannad.Ending

/-- A complete, uninterrupted presentation to the next title return. Each emitted
item identifies the source position and the actual presentation operation. -/
def visible (i : Instr) : List Instr := match i.op with
  | .event _ | .nar _ => [i]
  | _ => []

inductive Presentation (p : Program) : State → List Instr → Prop where
  | title {s : State} : s.cursor = none → Presentation p s []
  | showStep {s : State} {c : Cursor} {i : Instr} {t : State} {tail : List Instr} :
      s.cursor = some c → p.fetch c = some i → transition p s .advance = some t →
      Presentation p t tail → Presentation p s (visible i ++ tail)

theorem Presentation.unique {p : Program} {s : State} {xs ys : List Instr}
    (a : Presentation p s xs) (b : Presentation p s ys) : xs = ys := by
  induction a generalizing ys with
  | title none =>
    cases b with
    | title => rfl
    | showStep cursor _ _ _ => simp_all
  | showStep cursor ins step _ ih =>
    cases b with
    | title => simp_all
    | showStep cur' ins' step' tail =>
      have eq := Option.some.inj (cursor.symm.trans cur')
      cases eq
      cases Option.some.inj (ins.symm.trans ins')
      cases Option.some.inj (step.symm.trans step')
      rw [ih tail]

def flags : List Slot := [⟨.f,314⟩,⟨.f,512⟩,⟨.f,513⟩,⟨.f,307⟩,⟨.f,321⟩]
def agrees (r model : Store) := ∀ k ∈ flags, r.read k = model.read k

def observedExpr : Expr → Bool := readsOnly (fun k => flags.contains k)

private theorem observed_eval {r model : Store} {e : Expr} (h : agrees r model) (bound : observedExpr e = true) :
    e.eval r = e.eval model :=
  eval_eq_on_reads (allow := fun k => flags.contains k) (s := r) (t := model)
    (fun k member => h k (List.contains_iff_mem.mp member)) bound

/-- A template can only read the five ending flags, update unrelated slots, present
source instructions, and follow local branches to the title. -/
def render (code : Code) (model : Store) (pc : Nat) : Nat → Option (List Instr)
  | 0 => none
  | n+1 => do
    let i ← code.fetch pc
    let next := pc+1
    match i.op with
    | .returnmenu => return []
    | .nar _ | .event _ => return i :: (← render code model next n)
    | .set k _ => guard (!flags.contains k); render code model next n
    | .test e alt => guard (observedExpr e); render code model (if e.eval model != 0 then next else alt) n
    | .go target => render code model target n
    | _ => none

theorem render_sound {p : Program} {code : Code} {sc : Nat} {s : State} {pc : Nat}
    {model : Store} {fuel : Nat} {xs : List Instr}
    (lookup : ∀ pc, p.fetch ⟨sc,pc⟩ = code.fetch pc)
    (cur : s.cursor = some ⟨sc,pc⟩) (h : agrees s.regs model)
    (ok : render code model pc fuel = some xs) : Presentation p s xs := by
  induction fuel generalizing s pc xs with
  | zero => contradiction
  | succ n ih =>
    cases ins : code.fetch pc with
    | none => simp [render,ins] at ok
    | some i =>
      have game := (lookup pc).trans ins
      have stepEq : transition p s .advance = execute p s ⟨sc,pc⟩ i.op .advance := by simp [transition,cur,game]
      cases op : i.op <;> simp [render,ins,op,guard] at ok <;> try contradiction
      all_goals rw [op] at stepEq
      case set k e =>
        split at ok <;> try contradiction
        rename_i away
        let u : State := {s with cursor := some ⟨sc,pc+1⟩, regs := s.regs.write k (e.eval s.regs)}
        have ag : agrees u.regs model := by
          intro r member
          have ne : r ≠ k := by intro eq; subst k; contradiction
          simpa [u,Store.read_write,ne] using h r member
        simpa [visible,op] using Presentation.showStep cur game stepEq (ih (s := u) rfl ag ok)
      case test e alt =>
        split at ok <;> try contradiction
        rename_i read
        by_cases z : e.eval model = 0
        · let u : State := {s with cursor := some ⟨sc,alt⟩}
          have step : transition p s .advance = some u := by simp [stepEq,execute,observed_eval h read,z,u]
          simpa [visible,op] using Presentation.showStep cur game step (ih (s := u) rfl h (by simpa [z] using ok))
        · let u : State := {s with cursor := some ⟨sc,pc+1⟩}
          have step : transition p s .advance = some u := by simp [stepEq,execute,observed_eval h read,z,u]
          simpa [visible,op] using Presentation.showStep cur game step (ih (s := u) rfl h (by simpa [z] using ok))
      case go target =>
        let u : State := {s with cursor := some ⟨sc,target⟩}
        simpa [visible,op] using Presentation.showStep cur game stepEq (ih (s := u) rfl h ok)
      case returnmenu =>
        subst xs
        simpa [visible,op] using Presentation.showStep cur game stepEq (.title (s := title p s) rfl)
      all_goals
        cases tail : render code model (pc+1) n <;> simp [tail] at ok
        subst xs
        let u : State := {s with cursor := some ⟨sc,pc+1⟩}
        simpa [visible,op] using Presentation.showStep cur game stepEq (ih (s := u) rfl h tail)

def model (d y1 y2 ky ka : Int) : Store :=
  [(⟨.f,314⟩,d),(⟨.f,512⟩,y1),(⟨.f,513⟩,y2),(⟨.f,307⟩,ky),(⟨.f,321⟩,ka)]

def templateModels : List Store := [
  model 0 0 0 0 0, model 1 0 0 0 0, model 0 0 0 1 0, model 1 0 0 1 0, model 0 0 0 0 1,
  model 0 1 0 0 0, model 0 0 1 0 0]

/-- With Kappei absent, the first three flags form a simplex and the
Kyou choice is independent. Kappei occupies the remaining isolated point. -/
private def prologues : List (Int × Int × Int) :=
  [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]

def models : List Store :=
  model 0 0 0 0 1 :: prologues.flatMap fun (a,b,c) => [0,1].map fun d => model a b c d 0

private theorem simplex (a b c : Int) :
    (a,b,c) ∈ prologues ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c ≤ 1 := by
  simp [prologues]
  omega

private theorem coords (a b c d e : Int) : flags.map (model a b c d e).read = [a,b,c,d,e] := rfl

/-- The concrete renderer's domain is exactly the integer polytope. -/
theorem models_iff (r : Store) :
    flags.map r.read ∈ models.map (fun m => flags.map m.read) ↔ seven r = true := by
  let f := fun n => r.read ⟨.f,n⟩
  change [f 314,f 512,f 513,f 307,f 321] ∈ _ ↔ _
  rw [models, List.map_cons, List.mem_cons, coords, List.mem_map]
  simp only [List.cons.injEq, and_true,
    List.mem_flatMap, seven, decide_eq_true_eq]
  constructor
  · rintro h
    rcases h with h | ⟨m,⟨⟨a,b,c⟩,hp,hd⟩,eq⟩
    · unfold f at h; omega
    · obtain ⟨d,bit,rfl⟩ := List.mem_map.mp hd
      rw [coords] at eq
      simp only [List.cons.injEq, and_true, f] at eq
      simp at bit
      have := (simplex _ _ _).mp hp
      omega
  · intro h
    by_cases he : f 321 = 1
    · left; unfold f at *; omega
    · right
      refine ⟨model (f 314) (f 512) (f 513) (f 307) 0, ⟨(f 314,f 512,f 513), (simplex _ _ _).mpr ?_,
        List.mem_map.mpr ⟨f 307, ?_, rfl⟩⟩, ?_⟩
      · unfold f at *; omega
      · simp; unfold f at *; omega
      · rw [coords]; simp only [List.cons.injEq, and_true, true_and]; unfold f at *; omega

/-- Section-local ending numbers are editorial. Their keys identify a whole
presentation from the original background and both monologue decisions. -/
def presentationKeys := ["bg010","bg010y","bg010-kyou","bg010y-kyou","bg010-kappei","bg010-yukine-28","bg010-yukine-33"]

def scene444Stream (p : Program) : Option Code :=
  (p.findScene? 444).map Scene.stream

def templatesFor (code : Code) : List (List Instr) :=
  templateModels.map (fun m => (render code m 0 100).getD [])

def templateFor (p : Program) (key : String) : Option (List Instr) := do
  let code ← scene444Stream p
  let idx ← presentationKeys.findIdx? (· == key)
  let m ← templateModels[idx]?
  render code m 0 100

def entryGuard (p : Program) (xs : List Instr) : Expr :=
  match scene444Stream p with
  | none => .lit 0
  | some code =>
    (models.filter (fun m => render code m 0 100 == some xs)).foldl
      (fun acc m => .bin .or acc (flags.foldl
        (fun e k => .bin .and e (.bin .eq (.read k) (.lit (m.read k)))) (.lit 1))) (.lit 0)

def checkEndingCardCode (code : Code) (s : State) (xs : List Instr) (source : Instr) : Bool :=
  s.cursor == some ⟨444,0⟩ && xs.contains source && render code s.regs 0 100 == some xs

def checkEndingCardFor (p : Program) (s : State) (xs : List Instr) (source : Instr) : Bool :=
  (scene444Stream p).any (checkEndingCardCode · s xs source)

end Clannad.Ending
