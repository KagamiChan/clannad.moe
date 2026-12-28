import Clannad.SafeTagSemantics
import Clannad.FormulaTruth
import Clannad.Verify.EndingGuidance

namespace Clannad.Verify.StoryFacts

/-- Destination PCs of the numbered episodes. The prologue at PC 0
is separate. Episodes 6 and 7 have two callers each. -/
def episodes : List Nat := [33,152,206,284,377,423,496,580,677,775,876,922]

structure Visits where
  afterStory : Bool
  nagisa : Bool := false
  akio : Bool := false
  chapters : List Nat := []
  deriving DecidableEq, Hashable, Inhabited

def record (v : Visits) (c : Cursor) : Visits :=
  if c == ⟨6426,218⟩ then {v with nagisa := true}
  else if c == ⟨6800,4351⟩ then {v with akio := true}
  else if c.scene == 6900 && episodes.contains c.pc then {v with chapters := v.chapters ++ [c.pc]}
  else v

/-- Every prefix is in order, including early exits. Completion, rather
than simply arriving on the route, requires the entire school sequence. -/
def valid (v : Visits) (c : Cursor) :=
  let expected := if v.afterStory then episodes.drop 10 else episodes.take 10
  v.chapters.isPrefixOf expected &&
  (c.scene != 7200 || v.akio) &&
  (v.afterStory || v.chapters.length < 10 || v.nagisa) &&
  (c != ⟨6514,340⟩ || (!v.afterStory && v.chapters == episodes.take 10)) &&
  (c != ⟨6802,3677⟩ || (v.afterStory && v.chapters == episodes.drop 10))

private abbrev Control := Cursor × List Cursor
private abbrev Point := Control × Visits

private def edges (c : Cursor) (ks : List Cursor) (o : Op) : List Control :=
  let next := {c with pc := c.pc+1}
  match o with
  | .test _ j => [(next,ks),({c with pc := j},ks)]
  | .go j => [({c with pc := j},ks)]
  | .call sc j => [(⟨sc,j⟩, next::ks)]
  | .jump sc j => [(⟨sc,j⟩,ks)]
  | .returnmenu => []
  | .ret => match ks with
    | [] => []
    | k::rest => [(k,rest)]
  | _ => [(next,ks)]

private theorem edges_sound {p s t c o a d}
    (step : execute p s c o a = some t) (cur : t.cursor = some d) :
    (d,t.stack) ∈ edges c s.stack o := by
  revert cur
  refine execute_cases (motive := fun op _ u => u.cursor = some d →
    (d,u.stack) ∈ edges c s.stack op) step ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp_all [edges,title] <;> split at * <;> simp_all [title]

private def balance : Slot := ⟨.g,0⟩

private def nondecreasing (o : Op) :=
  o.destination != some balance || o == .set balance (.bin .add (.read balance) (.lit 1))

private theorem preserve {p s t c o a} (step : execute p s c o a = some t)
    (stay : t.cursor.isSome) (good : nondecreasing o) :
    s.regs.read balance ≤ t.regs.read balance := by
  revert stay good
  refine execute_cases (motive := fun op _ u => u.cursor.isSome → nondecreasing op →
    s.regs.read balance ≤ u.regs.read balance) step ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp_all [nondecreasing,Op.destination,Store.read_write,title] <;>
    split at * <;> simp_all [Expr.eval]
  omega

private def guardPC : Cursor := ⟨6800,4350⟩
private def redirect : Cursor := ⟨6800,4351⟩
private def guardOp := Op.test (.bin .gt (.read balance) (.lit 10)) 4352

private def safe (x : Point) (o : Op) :=
  let c := x.1.1
  valid x.2 c && (!(x.2.akio || c == redirect) || nondecreasing o) &&
    (edges c x.1.2 o).all fun y => y.1 != redirect || (c == guardPC && o == guardOp)

private def expand (x : Point) (o : Op) : List Point :=
  (edges x.1.1 x.1.2 o).map fun y => (y, record x.2 x.1.1)

private def boot (e : Entry) : Point := ((⟨e.scene,0⟩,[]),{afterStory := e.scene == 6800})

private abbrev Table := Std.HashSet Point

-- A missing opcode has no in-run successor, just like returnmenu.
-- The table is untrusted. Recheck every edge, including both test arms.
private def search (p : Program) : Option Table := Id.run do
  let mut todo := p.entries.toList.map boot
  let mut seen := ({} : Table)
  while !todo.isEmpty do
    let x::xs := todo | break
    todo := xs
    let (old,updated) := seen.containsThenInsert x
    seen := updated
    if old then continue
    let o := ((p.fetch x.1.1).map Instr.op).getD .returnmenu
    if seen.size > 600000 || !safe x o then return none
    todo := expand x o ++ todo
  return some seen

def check (p : Program) :=
  (search p).any fun fs =>
    p.entries.all (fun e => fs.contains (boot e)) && fs.toList.all fun x =>
      let o := ((p.fetch x.1.1).map Instr.op).getD .returnmenu
      safe x o && (expand x o).all fs.contains

/-- Single uninterrupted run from either entry. Count a visit on executing
the first instruction of an episode, before any later interruption. -/
inductive Play (p : Program) : State → Visits → Prop where
  | start (e : Entry) (entry : e ∈ p.entries) (names : NameMode) (r : Store) :
      Play p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)}
        {afterStory := e.scene == 6800}
  | step {s t v c a} : Play p s v → s.cursor = some c → transition p s a = some t →
      t.cursor.isSome → Play p t (record v c)

private theorem gate {p s t a} (step : execute p s guardPC guardOp a = some t)
    (pos : t.cursor = some redirect) : 11 ≤ t.regs.read balance := by
  cases a <;> simp [guardPC,guardOp,execute,Expr.eval,truth] at step

  split at step <;> subst t <;> simp [redirect] at * <;> omega

theorem check_sound {p s v c} (ok : check p) (play : Play p s v) (pos : s.cursor = some c) :
    valid v c ∧ (c.scene = 7200 → 11 ≤ s.regs.read ⟨.g,0⟩) := by
  unfold check at ok
  cases tab : search p <;> simp only [tab,Option.any, Bool.false_eq_true] at ok
  rename_i fs
  simp only [Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,List.all_eq_true,
    Std.HashSet.mem_toList,← Std.HashSet.mem_iff_contains] at ok
  have inv : ((c,s.stack),v) ∈ fs ∧ ((v.akio || c == redirect) → 11 ≤ s.regs.read balance) := by
    induction play generalizing c with
    | start e he names r =>
      cases Option.some.inj pos
      exact ⟨ok.1 e he,by simp [redirect]⟩
    | @step s t v k a _ cur tr stay ih =>
      obtain ⟨mem,lo⟩ := ih cur
      have h := ok.2 _ mem
      simp only [transition,cur] at tr
      cases f : p.fetch k <;> simp [f] at tr
      rename_i i
      simp only [f,Option.map,Option.getD,safe,Bool.and_eq_true,List.all_eq_true,
        ← Std.HashSet.mem_iff_contains] at h
      have edge := edges_sound tr pos
      refine ⟨h.2 _ (List.mem_map.mpr ⟨_,edge,rfl⟩),?_⟩
      intro test
      by_cases atGate : c = redirect
      · have fromGate := h.1.2 _ edge
        simp [atGate] at fromGate
        rw [fromGate.1,fromGate.2] at tr
        exact gate tr (by rw [pos,atGate])
      have prior : (v.akio || k == redirect) = true := by
        simp [atGate] at test
        simp [record,redirect] at test ⊢
        repeat
          first | split at test | solve | simp_all
      exact Int.le_trans (lo prior) (preserve tr stay (by simpa [prior] using h.1.1.2))
  have h := ok.2 _ inv.1
  simp only [safe,Bool.and_eq_true] at h
  refine ⟨h.1.1.1,fun eq => inv.2 ?_⟩
  have live := h.1.1.1
  simp [valid,eq] at live
  simp [live]


open RouteGuidance

private def atOp (p : Program) (c : Cursor) (o : Op) :=
  (p.fetch c).map Instr.op == some o

/-- An observation is counted on its own VM instruction, independently
of whether a guide card was displayed. -/
private def seen (c : Cursor) : CardSite := {id := "visit", site := {cursor := c}}

private def before (p : Program) (g : Solver.Graph) (event : Cursor)
    (arms : List (CardSite × Bool)) (keys : List Nat) :=
  FormulaTruth.check p g {
    cards := [seen event], arms, keys, formula := .observed ⟨"", "visit"⟩ }

def bread (ev : RouteGuidance.Evidence) : Check Unit := do
  let present ← role ev "condition" 6425 668
  let some ch := ev.c.chapters["public/apr-25"]? | invalid "missing April 25"
  let absent ← one (ch.nodes.filter fun n => n.kind == "condition" &&
    (ev.c.goals[n.id]?.getD #[]).any (·.cursor == ⟨425,73⟩)) "common April 25 recap"
  for (node,key,route) in [(present,"breadSeen","nagisa"),(absent,"breadAbsent","public")] do
    let some #[r] := node.asideRefs | invalid "missing April 25 route"
    unless node.asideNoteIds == #[s!"node.{node.id}.aside.{key}"] && r.kind == "route" &&
        r.routeId == some route && r.effect == some "enter" do invalid "wrong April 25 bread polarity"
  let event : Cursor := ⟨6421,174⟩
  for (pc,serial) in [(163,18027520),(164,18027530),(174,18027630)] do
    unless atOp ev.p ⟨6421,pc⟩ (.nar (some serial)) do invalid "missing bread narration"
  dispatch ev ⟨6421,49⟩ (some 1) [] {dst := {cursor := event}}
  dispatch ev event none [] {dst := {cursor := ⟨6421,177⟩}}
  unless atOp ev.p ⟨424,8⟩ (.test (.bin .eq (.read ⟨.f,11⟩) (.lit 1)) 12) &&
      (← pos ev 6425 668) == ⟨6425,265⟩ && (← pos ev 425 206) == ⟨425,73⟩ &&
      atOp ev.p ⟨6421,177⟩ (.set ⟨.f,11⟩ (.lit 1)) &&
      before ev.p (Solver.buildGraph ev.p #[{cursor := event}]) event
        [(seen ⟨6425,265⟩,true),(seen ⟨425,73⟩,false)] [1089,11] do
    invalid "April 25 route does not determine the April 21 bread visit"

/-- Check each room independently. At the room test the log must equal
its flag, and at the entrance the log must still be empty. -/
def rooms (ev : RouteGuidance.Evidence) : Check Unit := do
  let building ← role ev "selection" 6428 769
  let some ids := building.searchRooms | invalid "missing room roster"
  let rows := [(251,0,253,256,822),(251,1,598,601,823),(903,0,905,912,824),(903,1,1093,1096,825)]
  unless ids.size == rows.length do invalid "wrong search room count"
  let graph := Solver.buildGraph ev.p (rows.toArray.map fun (_,_,_,pc,_) =>
    {cursor := ⟨6428,pc+1⟩})
  for id in ids, (menu,i,pc,first,flag) in rows do
    let test : Cursor := ⟨6428,pc⟩
    let start : Cursor := ⟨6428,first⟩
    let k : Slot := ⟨.f,flag⟩
    let e := Expr.bin .eq (.read k) (.lit 1)
    let some n := ev.c.nodes[id]? | invalid "missing first visit"
    let cond ← parent ev.c n
    let some (.observed r) := cond.conditionFormula | invalid "missing room condition"
    let o ← directSite ev n test
    unless (← resolve ev.c r).id == id && o.branch == some (e,false) &&
        atOp ev.p test (.test e first) && atOp ev.p start (.set k (.lit 1)) do
      invalid "room arm does not match the first-visit write"
    dispatch ev ⟨6428,menu⟩ (some i) [] {dst := {cursor := test}}
    dispatch ev test none [(flag,1)] {dst := {cursor := ⟨6428,159⟩},avoid := some start}
    let scene := Cursor.mk 6428 (first+1)
    dispatch ev test none [(flag,0)] {dst := {cursor := scene}}
    unless before ev.p graph scene ((seen scene,false)::(seen start,false)::FormulaTruth.paired test e none)
        [1089,flag] do invalid s!"repeatable room scene at {id}"


def tags (ev : RouteGuidance.Evidence) : Check Unit := do
  let akio ← role ev "quit" 7200 2383
  let nagisa ← role ev "quit" 6803 649
  for (ending,scene,kind) in [(akio,7200,Guide.EndingKind.good),(nagisa,6803,.true)] do
    unless (ending.endingMeta.map (·.safeTagId)) == some s!"node.{ending.id}.safeTag" &&
        ending.endingKind == some kind &&
        (ev.c.goals[ending.id]?.getD #[]).all (·.cursor.scene == scene) do
      invalid "wrong orb ending tag or scene"
  let low ← role ev "condition" 6800 10667
  let high ← role ev "condition" 6801 5055
  let some (.orbs (some 11) none none) := low.conditionFormula | invalid "expected eleven held orbs"
  let some (.orbs none none (some 13)) := high.conditionFormula | invalid "expected thirteen held orbs"
  unless low.conditionMatch == some .inverted && high.conditionMatch != some .inverted &&
      atOp ev.p ⟨6800,4326⟩ (.test (SafeTag.orbTest 11 false) 4350) &&
      atOp ev.p ⟨6801,2104⟩ (.test (SafeTag.orbTest 13 true) 2106) &&
      atOp ev.p guardPC guardOp && atOp ev.p redirect (.jump 7200 0) &&
      GlobalInvariants.checkEndings ev.p do invalid "incorrect held-orb gates"

private def callers : List (Nat × Nat) :=
  [(416,11),(418,12),(420,10),(422,12),(424,11),(6426,10),(6428,10),
   (6502,1235),(6506,10),(6511,997),(6800,27),(6802,8120)]

def chapters (ev : RouteGuidance.Evidence) : Check Unit := do
  let some world := ev.p.findScene? 6900 | invalid "missing Illusionary World"
  unless world.entries.toList.map (·.pc) == 0::episodes &&
      world.entries.toList.map (·.number) == List.range 13 &&
      callers.length == episodes.length do invalid "wrong numbered episode boundaries"
  let owner ← role ev "option" 416 11
  let some #[r] := owner.comment.bind (·.selectRefs) | invalid "missing Illusionary World route"
  unless r.kind == "route" && r.routeId == some "nagisa" &&
      owner.comment.bind (·.summaryId) == some s!"node.{owner.id}.comment.summary" do
    invalid "wrong Illusionary World summary"
  let entry ← role ev "date" 6426 562
  let finish ← role ev "quit" 6514 713
  unless (← pos ev 6426 562) == ⟨6426,218⟩ && (← pos ev 6514 713) == ⟨6514,340⟩ &&
      ev.c.sectionsByNode[entry.id]? == r.routeId && entry.dateRole == some "entry" &&
      ev.c.sectionsByNode[finish.id]? == r.routeId && finish.endingKind == some .good do
    invalid "missing Nagisa completion"
  let mut cards := #[]
  for (scene,line) in callers, pc in episodes do
    let n ← role ev "option" scene line
    let c ← pos ev scene line
    unless atOp ev.p c (.call 6900 pc) do invalid s!"wrong episode at {n.id}"
    dispatch ev c none [] {dst := {cursor := ⟨scene,c.pc+1⟩}}
    cards := cards.push n.id
  for (scene,pc) in [(426,423),(428,496)] do
    unless atOp ev.p ⟨scene,0⟩ (.call 6900 pc) do invalid "wrong shared episode"
    dispatch ev ⟨scene,0⟩ none [] {dst := {cursor := ⟨scene,1⟩}}
  witness ev (cards.extract 0 10) #[finish.id]
  witness ev #[cards[10]!] #[cards[11]!]

def findings (ev : RouteGuidance.Evidence) (sectionId : Option String) (wanted : String → Bool) :
    Array Finding := Id.run do
  let mut rows := #[]
  let mut audit := false
  let staticChecks := [("rooms","nagisa",rooms),("bread","public/apr-25",bread),("orbs","after-story",tags)]
  for (key,owner,verify) in ("world","public/apr-15",chapters) :: (if ev.certify then staticChecks else []) do
    let id := "story/" ++ key
    unless wanted id && sectionId.all (· == owner) do continue
    if key == "world" || key == "orbs" then audit := true
    if let .error (status,why) := verify ev then
      rows := rows.push (finding "routeGuidance" id status why none)
  if ev.certify && sectionId.all (["nagisa","fuuko","yukine","kotomi"].contains ·) &&
      wanted "story/qualifiers" && !SafeTag.histories ev.p ev.graph ev.c then
    rows := rows.push (finding "routeGuidance" "story/qualifiers" "ERROR" "incorrect ending choice history" none)
  if ev.certify && audit && !check ev.p then
    rows := rows.push (finding "routeGuidance" "story" "ERROR" "invalid chapter order or Akio entrance" none)
  return rows

end Clannad.Verify.StoryFacts
