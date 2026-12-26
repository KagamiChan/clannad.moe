import Steam.Compile
import Steam.Predicate
import Steam.Required

/-! Certify the choice quotient directly against the compiled CLANNAD VM.
A failed branch contributes false. A menu requires every legal continuation.
Construction descends in the choice and automatic control graphs. -/
namespace Steam.Reduction
open Clannad
abbrev Rows := Array Required.Row
abbrev Key := Cursor × List Cursor × Nat

def site (p : Compiled) (c : Cursor) (line : Nat) : String :=
  s!"{p.scenes[c.scene]?.getD ""}+{line}"

def state (c : Cursor) (stack : List Cursor) (s : Store) : Clannad.State :=
  {cursor := some c, stack, regs := s}

abbrev Post := Nat → String → Formula
def unrestricted : Post := fun _ _ => .lit true

def flag (k n : Nat) : Formula :=
  .fork (hash (k,n)) (some (.bin .eq (.read (slot k)) (.lit n))) (.lit true) (.lit false)

/-- Strengthen the existing coverage obligation only at terminal observations. -/
def atExit (rows : Rows) (allowed : Post) (expect : String → Formula) : Post :=
  fun i id =>
    let base := allowed i id
    if rows[i]?.any (fun r => r.children.isEmpty && r.site == id) then
      .fork (hash id) none base (expect id)
    else base

theorem atExit_spec {rows : Rows} {i : Nat} (b : i < rows.size)
    (leaf : rows[i].children.size = 0) (allowed : Post) (expect : String → Formula) (s : Store) :
    (atExit rows allowed expect i rows[i].site).eval s = true ↔
      (allowed i rows[i].site).eval s = true ∧ (expect rows[i].site).eval s = true := by
  have empty : rows[i].children.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr leaf
  simp only [atExit, getElem?_pos rows i b, Option.any_some, empty, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, Formula.eval, Formula.combine, Bool.and_eq_true]

def arm (name : String) (pass : Bool) := name ++ if pass then ":True" else ":False"

def observed (p : Compiled) (post : String → Formula) (c : Cursor) (s : Store) :=
  match p.program.fetch c with
  | some ⟨line, .test e _⟩ => (post (arm (site p c line) (e.eval s != 0))).eval s
  | _ => true

inductive Matches (p : Compiled) (rows : Rows) (post : Post) : Key → Store → Prop where
  | exit {c stack i s line}
      (fetch : p.program.fetch c = some ⟨line, .returnmenu⟩)
      (empty : stack = []) (bound : i < rows.size)
      (name : rows[i].site = site p c line) (leaf : rows[i].children.size = 0)
      (satisfies : (post i rows[i].site).eval s = true) :
      Matches p rows post (c, stack, i) s
  | menu {c stack i s line k opts}
      (fetch : p.program.fetch c = some ⟨line, .menu k opts⟩)
      (bound : i < rows.size) (name : rows[i].site = site p c line)
      (arity : rows[i].children.size = opts.size)
      (nonempty : 0 < opts.size) (covered : (post i rows[i].site).eval s = true)
      (all : ∀ j (h : j < rows[i].children.size),
        Matches p rows post (⟨c.scene,c.pc+1⟩,stack,rows[i].children[j]) (s.write k j)) :
      Matches p rows post (c, stack, i) s
  | advance {c stack i s d rest t}
      (step : transition p.program (state c stack s) .advance = some (state d rest t))
      (seen : observed p (post i) c s = true)
      (next : Matches p rows post (d,rest,i) t) : Matches p rows post (c,stack,i) s

abbrev Result (p : Compiled) (rows : Rows) (post : Post) (q : Key) :=
  Formula.Cert (Matches p rows post q)

abbrev Memo (p : Compiled) (rows : Rows) (post : Post) :=
  Formula.Memo Key (Matches p rows post)

variable {p : Compiled} {rows : Rows} {post : Post}

private def calculate (p : Compiled) (rows : Rows) (post : Post)
    (recall : ∀ q, StateM (Memo p rows post) (Result p rows post q))
    (q : Key) : StateM (Memo p rows post) (Result p rows post q) := do
  let (c,stack,i) := q
  let next := Cursor.mk c.scene (c.pc + 1)
  -- Control transfers preserve the store and generate no test observation.
  let follow {line op} (fetch : p.program.fetch c = some ⟨line,op⟩)
      (frames : List Cursor) (d : Cursor) (rest : List Cursor)
      (step : ∀ s, execute p.program (state c frames s) c op .advance = some (state d rest s))
      (silent : ∀ s, observed p (post i) c s = true) :
      StateM (Memo p rows post) (Result p rows post (c,frames,i)) := do
    let r ← recall (d,rest,i)
    return ⟨r.val, fun s pass => .advance
      (by simpa only [transition, state, fetch, Option.bind_eq_bind, Option.some_bind] using step s)
      (silent s) (r.property s pass)⟩
  match h : p.program.fetch c with
  | none => return Formula.reject
  | some ⟨line, op⟩ =>
    match op with
    | .returnmenu =>
      if e : stack = [] then
        if b : i < rows.size then
          if ok : rows[i].site = site p c line ∧ rows[i].children.size = 0 then
            return ⟨post i rows[i].site, fun _ pass => .exit h e b ok.1 ok.2 pass⟩
      return Formula.reject
    | .menu k opts =>
      if b : i < rows.size then
        if ok : rows[i].site = site p c line ∧ rows[i].children.size = opts.size ∧ 0 < opts.size then
          let kids := rows[i].children
          let r ← Formula.allChoices (fun (j : Fin kids.size) s =>
              Matches p rows post (next,stack,kids[j]) (s.write k j.val)) fun j => do
            let a ← recall (next,stack,kids[j])
            let b ← Formula.liftF (Formula.rewrite k (.lit j.val) a.val)
            return ⟨b.val, fun s pass => a.property _ (by simpa only [b.property, Expr.eval] using pass)⟩
          let out ← Formula.liftF (Formula.guardedJoin (post i rows[i].site) r.val)
          return ⟨out.val, by
            intro s pass
            simp only [out.property, Formula.combine, Bool.and_eq_true] at pass
            exact .menu h b ok.1 ok.2.1 ok.2.2 pass.1 fun j hj => r.property s pass.2 ⟨j,hj⟩⟩
      return Formula.reject
    | .set k e =>
      let r ← recall (next,stack,i)
      let a ← Formula.liftF (Formula.rewrite k e r.val)
      return ⟨a.val, by
        intro s pass
        rw [a.property] at pass
        exact .advance
          (by simp only [transition, state, h, Option.bind_eq_bind, Option.some_bind, execute, Option.pure_def, next])
          (by simp only [observed, h])
          (r.property _ pass)⟩
    | .test e pc =>
      let a ← recall (next,stack,i)
      let b ← recall (⟨c.scene,pc⟩,stack,i)
      let yes ← Formula.liftF (Formula.join none (post i (arm (site p c line) true)) a.val)
      let no ← Formula.liftF (Formula.join none (post i (arm (site p c line) false)) b.val)
      let out ← Formula.liftF (Formula.join (some e) yes.val no.val)
      return ⟨out.val, by
        intro s pass
        simp only [out.property, yes.property, no.property, Formula.combine, Bool.and_eq_true] at pass
        have step : transition p.program (state c stack s) .advance =
            some (if e.eval s != 0 then state next stack s else state ⟨c.scene,pc⟩ stack s) := by
          simp only [transition,state,h,Option.bind_eq_bind,Option.some_bind,execute,Option.pure_def,next]
        cases branch : (e.eval s != 0) <;>
          simp only [branch, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at pass step
        · exact .advance step (by simpa [observed,h,branch] using pass.1) (b.property s pass.2)
        · exact .advance step (by simpa [observed,h,branch] using pass.1) (a.property s pass.2)⟩
    | .go pc => follow h stack ⟨c.scene,pc⟩ stack (fun _ => rfl) (by simp [observed,h])
    | .jump sc pc => follow h stack ⟨sc,pc⟩ stack (fun _ => rfl) (by simp [observed,h])
    | .call sc pc => follow h stack ⟨sc,pc⟩ (next :: stack) (fun _ => rfl) (by simp [observed,h])
    | .ret =>
      match stack with
      | [] => return Formula.reject
      | d :: rest => follow h (d :: rest) d rest (fun _ => rfl) (by simp [observed,h])
    | _ => return Formula.reject

/-- Compute heights bottom-up on a finite dependency graph. A pending node
has provisional height zero. Cyclic guesses cannot enable recursion below:
each edge actually used by the proof must decrease the resulting rank. -/
private def heights {α : Type} [BEq α] [Hashable α] (vertices : List α)
    (deps : α → List α) (combine : α → List Nat → Nat) : Std.HashMap α Nat :=
  let rec visit (remaining : Nat) (v : α) : StateM (Std.HashMap α Nat) Nat := do
    if let some h := (← get)[v]? then return h
    match remaining with
    | 0 => return 0
    | n+1 =>
      modify (·.insert v 0)
      let children ← (deps v).mapM (visit n)
      let h := combine v children + 1
      modify (·.insert v h)
      return h
  let size := vertices.length
  (vertices.forM fun v => discard (visit size v)).run {} |>.2

private structure Ranks where
  height : Std.HashMap Nat Nat
  weight : Std.HashMap Cursor Nat

private def ranks (p : Compiled) (rows : Rows) : Ranks :=
  let height := heights (List.range rows.size)
    (fun i => (rows[i]?.map (·.children.toList)).getD []) (fun _ => List.foldl max 0)
  let pcs := p.program.sceneList.flatMap fun s =>
    (List.range s.stream.extent).map (Cursor.mk s.id)
  let deps := fun (c : Cursor) =>
    let next := Cursor.mk c.scene (c.pc+1)
    match (p.program.fetch c).map Instr.op with
    | some (.test _ pc) => [next,⟨c.scene,pc⟩]
    | some (.go pc) => [⟨c.scene,pc⟩]
    | some (.jump sc pc) => [⟨sc,pc⟩]
    | some (.call sc pc) => [next,⟨sc,pc⟩]
    | some (.set ..) => [next]
    | _ => []
  let weight := heights pcs deps fun c ns =>
    match (p.program.fetch c).map Instr.op with
    | some (.call ..) => ns.sum
    | _ => ns.foldl max 0
  ⟨height,weight⟩

private def Ranks.rank (r : Ranks) (q : Key) : Nat × Nat :=
  let (c,stack,i) := q
  (r.height[i]?.getD 0, ((c :: stack).map fun k => r.weight[k]?.getD 0).sum)

/-- Menus descend in the choice DAG. Automatic steps spend PC credit,
including prepaid return frames. Reject any non-descending dependency. -/
private def solve (ranks : Ranks) (q : Key) :
    StateM (Memo p rows post) (Result p rows post q) := do
  -- Cache decisions. A deterministic prefix has just one continuation.
  let decision := match (p.program.fetch q.1).map Instr.op with
    | some (.menu ..) | some (.test ..) => true
    | _ => false
  if decision then
    if let some r := (← get).states.get? q then return r
  let r ← calculate p rows post (fun k =>
    if _h : Prod.Lex (· < ·) (· < ·) (ranks.rank k) (ranks.rank q) then solve ranks k
    else pure Formula.reject) q
  if decision then modify fun m => {m with states := m.states.insert q r}
  return r
termination_by ranks.rank q
decreasing_by exact _h

def precondition (p : Compiled) (rows : Rows) (post : Post) (entry root : Nat) :=
  (solve (p := p) (rows := rows) (post := post) (ranks p rows) (⟨entry,0⟩,[],root)).run' {}

def check (p : Compiled) (rows : Rows) (entry root : Nat) (s : Store) (post : Post := unrestricted) :=
  ((Formula.evaluate s (precondition p rows post entry root).val).run' {}).val

theorem check_sound {entry root s} (ok : check p rows entry root s post = true) :
    Matches p rows post (⟨entry,0⟩,[],root) s :=
  (precondition p rows post entry root).property s (((Formula.evaluate s _).run' {}).property.trans ok)


/-- Successful chapter paths using only advance and indexed choice actions. -/
inductive Avoids (p : Compiled) (goal : String) (pick : Required.Pick) :
    Cursor → List Cursor → Store → Prop where
  | done {c s line} (fetch : p.program.fetch c = some ⟨line, .returnmenu⟩)
      (hit : site p c line = goal) : Avoids p goal pick c [] s
  | advance {c stack s d rest t}
      (step : transition p.program (state c stack s) .advance = some (state d rest t))
      (tail : Avoids p goal pick d rest t) : Avoids p goal pick c stack s
  | choose {c stack s line k opts j}
      (fetch : p.program.fetch c = some ⟨line, .menu k opts⟩)
      (valid : j < opts.size) (other : (site p c line, j) ≠ pick)
      (tail : Avoids p goal pick ⟨c.scene,c.pc+1⟩ stack (s.write k j)) :
      Avoids p goal pick c stack s

theorem Matches.avoids {c stack s i goal pick}
    (m : Matches p rows post (c,stack,i) s) (path : Avoids p goal pick c stack s) :
    Required.Avoids rows goal pick i := by
  induction path generalizing i with
  | done fetch hit =>
    cases m with
    | exit f _ b name leaf =>
      simp [fetch] at f
      exact .done b (name.trans (by rw [← f]; exact hit)) leaf
    | menu f => simp [fetch] at f
    | advance step => simp [transition,state,fetch,execute,title] at step
  | advance step _ ih =>
    cases m with
    | exit f | menu f => simp [transition,state,f,execute,title] at step
    | advance move _ next =>
      rw [step] at move; simp [state] at move
      obtain ⟨rfl,rfl,rfl⟩ := move
      exact ih next
  | choose fetch valid other _ ih =>
    cases m with
    | exit f => simp [fetch] at f
    | advance step => simp [transition,state,fetch,execute] at step
    | menu f b name arity _ _ all =>
      simp [fetch] at f
      obtain ⟨rfl,rfl,rfl⟩ := f
      have j := arity.symm ▸ valid
      exact .step b j (by rwa [name]) (ih (all _ j))

theorem Matches.realize {q s goal pick}
    (m : Matches p rows post q s) (path : Required.Avoids rows goal pick q.2.2) :
    Avoids p goal pick q.1 q.2.1 s := by
  induction m with
  | exit fetch empty bound name leaf =>
    dsimp only at path
    cases path with
    | done _ hit _ => simp only [empty]; exact .done fetch (name.symm.trans hit)
    | step _ option => omega
  | advance move _ _ ih => exact .advance move (ih path)
  | menu fetch bound name arity positive _ _ ih =>
    dsimp only at path
    cases path with
    | done _ _ leaf => omega
    | step _ option other rest =>
      exact .choose fetch (arity ▸ option) (by rwa [← name]) (ih _ option rest)

theorem batch_sound {entry root s back goal labels picks}
    (ok : check p rows entry root s post = true)
    (pass : Required.batch rows back root goal labels picks = true) :
    ∀ pick ∈ labels, picks.contains pick = false ↔ Avoids p goal pick ⟨entry,0⟩ [] s := by
  intro pick mem
  have m := check_sound ok
  exact ((Required.batch_sound pass).2 pick mem).trans ⟨m.realize, m.avoids⟩

end Steam.Reduction
