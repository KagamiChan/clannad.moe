import Clannad.Verify.BadgeClaims

namespace Clannad.Verify.RouteEntry

/-- A concrete observation, including the scoped choices before its action. -/
structure Visit where
  state : State
  memory : Choices
  action : Action

inductive Prefix (p : Program) : State → Choices → Prop where
  | start : Prefix p {} {}
  | step {s t m a} : Prefix p s m → transition p s a = some t →
      Prefix p t (recordChoice p m s a)

/-- The source action must execute. Entering from title clears all sources. -/
inductive Since (p : Program) (v : Visit) : State → Choices → Prop where
  | first {t} : Prefix p v.state v.memory → v.state.cursor.isSome = true →
      transition p v.state v.action = some t →
      Since p v t (recordChoice p v.memory v.state v.action)
  | step {s t m a} : Since p v s m → s.cursor.isSome = true →
      transition p s a = some t → Since p v t (recordChoice p m s a)

structure Pair (p : Program) where
  src : Visit
  dst : Visit
  path : Since p src dst.state dst.memory
  active : dst.state.cursor.isSome = true
  legal : ∃ u, transition p dst.state dst.action = some u

private structure Player (p : Program) where
  s : State := {}
  m : Choices := {}
  past : List Visit := []
  pairs : List (Pair p) := []
  reached : Prefix p s m
  before : ∀ v ∈ past, Since p v s m

private def tick {p : Program} (sources targets : Std.HashSet Cursor) (x : Player p)
    (a : Action) : Option (Player p) :=
  match run : transition p x.s a with
  | none => none
  | some t =>
    let next := recordChoice p x.m x.s a
    let reached := Prefix.step x.reached run
    match pos : x.s.cursor with
    | none => some ⟨t,next,[],x.pairs,reached,by simp⟩
    | some c =>
      let v := Visit.mk x.s x.m a
      have on : x.s.cursor.isSome = true := by simp [pos]
      let pairs := if targets.contains c then
          x.past.attach.foldl (fun acc u =>
            ⟨u.val,v,x.before u.val u.property,on,t,run⟩ :: acc) x.pairs
        else x.pairs
      let past := if sources.contains c then v::x.past else x.past
      some ⟨t,next,past,pairs,reached,by
        intro u h
        have step := fun w mem => Since.step (x.before w mem) on run
        dsimp [past] at h
        split at h
        · rcases List.mem_cons.mp h with rfl|mem
          · exact Since.first x.reached on run
          exact step _ mem
        exact step _ h⟩

/-- Untrusted input words, selected by greedy set cover over successful
interventions. A/B enter from title, digits choose, Y answers yes, and
!n. interrupts after n automatic steps. No destinations or claims are
encoded. Recompute every step on the program under verification. -/
private def words : List String := [
  "A00000100000000000000000000001000000101000001000100000A00000010000000000001000100000000100000000000000000000000000000010A00000011000000010000000000000000000000000001000100000000010100A0000000000000000000000001001100010000001000A00100010000000000000000000000000010000001101010111A000000000000000000100000000000000000000101A000000000000000000000000100000100A0000000000000000000000010100000100011A00000000000000000000000000000A0000001000000000000000000000010000001010000010000A00000011000000010000000000000000000000000001000100000000010100!134.A0000001000000000000000000000101000000101000011110110000100100000YB000000000001101100001000!278.B00000000100B000000000000110000100!2770.B0000000000111000010010",
  "A00000100000000000000000000001000000101000001000100000A00000010000000000001000100000000100000000000000000000000000000010A0000001100000001000000100000000000000000000000111100001000100000",
  "A00000110000000100000000000000000000000001000",
  "A11101001100000010001100001110000100001100111000000001000010",
  "A111010110000011000010021000000000000000101",
  "A000001100000001000000000000000000000000000101000110",
  "A111011001000000000000010000001000001000000000100100000101010",
  "A00000100000000000000000000001000000101000001000100000A00000010000000000001000100000000100000000000000000000000000000010A00000011000000010000001000000000000000000000001111000010000001000",
  "A00000100000000000000000000001000000101000001000100000A00000010000000000001000100000000100000000000000000000000000000010A00000011000000010000000000000000000000000001000100000000010100A0000000000000000000000001001100010000001000A001000100000000000000000000100000010000010100000001000100000",
  "A00000000000000000000001101000000",
  "A01000110000010010000000000000000000000000",
  "A111010011011101101010000100011",
  "A111010110000011000011101010000100011",
  "A000000000000000010020010100000100011",
  "A00000001000000000100000000001100010000101",
  "A010000101000000000000000100000000000001100000000101",
  "A000001000000000000000100000000000000000010101",
  "A000001000000000000000000000000000100",
  "A01000100000000000000000000000000000000110",
  "A000001000000000000000000000000110001000100000",
  "A01101000011000110000101101100000111110111",
  "A000001000000000000100010000000010000000000001001000000001000100000",
  "A0000010000000000000000000000001100010000001000",
  "A00000100000000000000000000001000000101000001000100000A00000010000000000001000100000000100000000000000000000000000000010A00000011000000010000000000000000000000000001000100000000010100A00000000000000000000000010011001100"]

private def play (p : Program) (sources targets : Std.HashSet Cursor) (word : String) :
    List (Pair p) := Id.run do
  let mut x : Player p := {reached := .start, before := by simp}
  let mut inputs := word.toList
  let mut wait := 0
  for _ in [:250000] do
    if inputs.head? == some '!' then
      let digits := inputs.tail.takeWhile Char.isDigit
      let some n := (String.mk digits).toNat? | break
      wait := n
      inputs := '~' :: inputs.drop (digits.length + 2)
    let auto := x.s.cursor.any fun c => (p.fetch c).any fun i =>
      !(i.op matches .menu .. | .dialog _)
    let mut a := Action.advance
    if wait > 0 then wait := wait - 1
    else if !auto || inputs.head? == some '~' then
      let h::rest := inputs | break
      inputs := rest
      a := match h with
        | 'A' => .enter 0
        | 'B' => .enter 1
        | 'Y' => .answer true
        | '~' => .interrupt
        | _ => .choose (h.toNat - '0'.toNat)
    let some y := tick sources targets x a | break
    x := y
  return x.pairs

structure Index where
  program : Program
  catalog : Catalog
  pairs : List (Pair program)

def build (p : Program) (c : Catalog) (chapters : Array Guide.Section) : Index :=
  let enters := (chapters.flatMap badgeClaims).filter (·.badge.effect == "enter")
  let index := fun (ids : Array String) => Std.HashSet.ofList
    (ids.toList.flatMap fun id => (sitesFor c id).toList.map (·.site.cursor))
  let src := index (enters.map (·.id))
  let dst := index (enters.flatMap fun q => routeTargets q.badge.key)
  ⟨p,c,if enters.isEmpty then [] else words.flatMap (play p src dst)⟩

def hit (c : Catalog) (id : String) (v : Visit) :=
  (sitesFor c id).any fun z => z.matches v.state v.action v.memory

def check {p : Program} (pairs : List (Pair p)) (c : Catalog) (id route : String) :=
  pairs.any fun pair => hit c id pair.src && (routeTargets route).any (hit c · pair.dst)

theorem check_sound {p : Program} {pairs : List (Pair p)} {c : Catalog} {id route : String}
    (ok : check pairs c id route = true) :
    ∃ u v : Visit, hit c id u = true ∧ Since p u v.state v.memory ∧ v.state.cursor.isSome = true ∧
      (∃ t, transition p v.state v.action = some t) ∧
      ∃ dst ∈ routeTargets route, hit c dst v = true := by
  obtain ⟨pair,_,h⟩ := List.any_eq_true.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,lt,e⟩ := Array.any_eq_true.mp b
  exact ⟨pair.src,pair.dst,a,pair.path,pair.active,pair.legal,_,Array.getElem_mem lt,e⟩


private theorem notEnter {p : Program} {s t : State} {a : Action}
    (on : s.cursor.isSome = true) (step : transition p s a = some t) :
    ((fun x : Action => !(x matches .enter _)) a) = true := by
  obtain ⟨c,loc⟩ := Option.isSome_iff_exists.mp on
  cases a <;> try rfl
  cases f : p.fetch c <;> simp [transition,loc,f] at step
  rename_i i
  cases op : i.op <;> simp [op,execute] at step

theorem Since.sameRun {p : Program} {v : Visit} {s : State} {m : Choices}
    (h : Since p v s m) :
    ∃ tail, Epoch.sameRun.permits (v.action :: tail) = true ∧
      replay p v.state (v.action :: tail) = some s := by
  induction h with
  | first _ on step => exact ⟨[],by simpa [Epoch.permits] using notEnter on step,by simp [replay,step]⟩
  | @step s t m a _ on step ih =>
    obtain ⟨tail,ok,res⟩ := ih
    refine ⟨tail ++ [a],?_,?_⟩
    · have h := notEnter on step
      simp [Epoch.permits] at ok h ⊢
      exact ⟨ok.1,ok.2,h⟩
    · rw [← List.cons_append,replay_append,res]; simp [replay,step]
end Clannad.Verify.RouteEntry
