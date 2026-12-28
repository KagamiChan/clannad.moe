import Clannad.HiddenOutcome
import Clannad.MenuOutcome

namespace Clannad.Verify.Basketball
open HiddenOutcome

/-! Cutpoints are the observable tests, invitations, and changes of day.
Start at 6428:158 with any store and caller stack. Both 6429 and the
6728/6729 detour rejoin at 6430. Stop at a result or an explicit exit.
An edge contracts only uninterrupted advances. A menu consumes exactly one
answer first. The symbolic interval checker proves the *whole* frame, so a
retry needs no bound and no assumption about earlier recruiting order. -/

private abbrev f := Slot.mk .f
private abbrev g := Slot.mk .g
private def on (i : Nat) (v : Int := 1) := Expr.bin .eq (.read (f i)) (.lit v)

structure Edge where
  dst : Cursor
  patch : Patch := {}

inductive Block where
  | auto (out : Edge)
  | guard (e : Expr) (jump : Nat) (yes no : Edge)
  | menu (arms : List Edge)
  | write (k : Slot) (e : Expr)

def Edge.answer (x : Edge) (i : Nat) : Patch :=
  {x.patch with regs := (f 1089,i) :: x.patch.regs}

def Edge.check (p : Program) (c : Cursor) (x : Edge) :=
  segment p c x.dst [] x.patch

def Block.check (p : Program) (c : Cursor) : Block → Bool
  | .auto x => x.check p c
  | .guard e j y n => instr p c (.test e j) &&
      y.check p ⟨c.scene,c.pc+1⟩ && n.check p ⟨c.scene,j⟩
  | .menu xs => !xs.isEmpty && (List.range xs.length).all fun i =>
      xs[i]?.any fun x => pick p c x.dst xs.length i [] (x.answer i)
  | .write k e => instr p c (.set k e)

structure Point where
  pos : Cursor
  regs : Store

def Point.atVM (a : Point) (s : State) :=
  s.cursor = some a.pos ∧ ∀ k, s.regs.read k = a.regs.read k

def Edge.apply (x : Edge) (r : Store) : Point := ⟨x.dst,x.patch.regs ++ r⟩

/-- Inputs are absent at automatic cutpoints. Only a physical menu accepts
an index. The abstract store shadows earlier writes without normalizing it. -/
def Block.next (a : Point) : Block → Option Nat → Option Point
  | .auto x, none => some (x.apply a.regs)
  | .guard e _ y n, none => some ((if e.eval a.regs != 0 then y else n).apply a.regs)
  | .menu xs, some i => xs[i]?.map fun x => ⟨x.dst,(x.answer i).regs ++ a.regs⟩
  | .write k e, none => some ⟨⟨a.pos.scene,a.pos.pc+1⟩,(k,e.eval a.regs)::a.regs⟩
  | _, _ => none

def labels (i : Option Nat) (n : Nat) :=
  (i.map Action.choose).toList ++ List.replicate n Action.advance

def Realizes (p : Program) (s : State) (i : Option Nat) (b : Point) :=
  ∃ n t, replay p s (labels i n) = some t ∧ t.stack = s.stack ∧ b.atVM t

private theorem frame {x : Patch} {s t : State} {a : Point} (h : a.atVM s)
    (m : x.Matches s t) (k : Slot) : t.regs.read k = (x.regs ++ a.regs).read k := by
  rw [m.2.2,Patch.read,h.2,Store.read,Store.read,List.lookup_append]
  cases x.regs.lookup k <;> rfl

private theorem same {a : Point} {s : State} (h : a.atVM s) (e : Expr) :
    e.eval s.regs = e.eval a.regs := by
  induction e <;> simp_all [Expr.eval,Point.atVM]

private theorem automatic {p : Program} {a : Point} {s u : State} {x : Edge} {c : Cursor}
    (ok : x.check p c) (h : a.atVM s) (pos : u.cursor = some c)
    (stk : u.stack = s.stack) (regs : u.regs = s.regs)
    (pre : s = u ∨ transition p s .advance = some u) :
    Realizes p s none (x.apply a.regs) := by
  obtain ⟨n,t,path,cur,stack,patch,_⟩ := segment_sound ok pos (by simp [GuidanceDispatch.Knows])
  exact ⟨if s = u then n else n+1,t,by
    rcases pre with rfl | move
    · simpa [labels] using path
    · by_cases eq : s = u <;> simp [labels,eq,List.replicate_succ,replay,move,path],
    stack.trans stk,cur,frame (a := ⟨c,a.regs⟩) ⟨pos,by rw [regs]; exact h.2⟩ patch⟩

theorem block_sound {p : Program} {a b : Point} {s : State} {q : Block} {i : Option Nat}
    (ok : q.check p a.pos) (h : a.atVM s) (pred : q.next a i = some b) :
    Realizes p s i b := by
  cases q <;> cases i <;> simp [Block.next] at pred
  case auto.none => exact pred ▸ automatic ok h h.1 rfl rfl (.inl rfl)
  case guard.none e j y n =>
    simp only [Block.check,Bool.and_eq_true] at ok
    split at pred <;> subst b
    · exact automatic (u := {s with cursor := some ⟨a.pos.scene,j⟩}) ok.2 h rfl rfl rfl
        (.inr (by simp [step ok.1.1 h.1,execute,same h, *]))
    · exact automatic (u := {s with cursor := some ⟨a.pos.scene,a.pos.pc+1⟩}) ok.1.2 h rfl rfl rfl
        (.inr (by simp [step ok.1.1 h.1,execute,same h, *]))
  case menu.some xs i =>
    obtain ⟨x,hx,rfl⟩ := pred
    have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).choose)
    obtain ⟨u,move,n,t,path,pos,stk,m,_⟩ := pick_sound
      (show pick p a.pos x.dst xs.length i [] (x.answer i) from by simpa [hx] using pass)
      h.1 (by simp [GuidanceDispatch.Knows])
    exact ⟨n,t,by simpa [labels,replay,move] using path,stk,pos,frame h m⟩
  case write.none k e =>
    subst b
    exact ⟨1,{s with cursor := some ⟨a.pos.scene,a.pos.pc+1⟩, regs := s.regs.write k (e.eval a.regs)},
      by simp [labels,replay,step (show instr p a.pos (.set k e) from ok) h.1,execute,same h],
      rfl,rfl,fun j => by
        rw [Store.read_write,h.2]
        by_cases eq : j = k <;> simp [Store.read,List.lookup_cons,eq,beq_false_of_ne]⟩

abbrev Graph := List (Cursor × Block)

private def toPc (sc pc : Nat) (regs : Store := []) (sys : Option Bool := none) : Edge :=
  ⟨⟨sc,pc⟩,⟨regs,sys⟩⟩
private def localize (sc : Nat) (xs : List (Nat × Block)) : Graph :=
  xs.map fun (i,q) => (⟨sc,i⟩,q)
private def mark (i : Nat) : Slot × Int := (f i,1)
private def search (pc : Nat) (writes : Store := []) := toPc 6428 pc writes
private def day (sc : Nat) := toPc sc 0
private def withMei := Expr.bin .and (on 17) (on 18 0)
private def practice := Expr.bin .or (on 27) (.bin .and (on 17) (on 18))

/-- Visited locations form a set. Only the first visit can invite a
player. Declining the first invitation can expose a second one. -/
def recruitment : Graph :=
  let retry := search 159
  let join := fun i => search 1348 [mark i]
  let visit := fun flag fresh => Block.guard (on flag) fresh retry (search fresh)
  localize 6428 [
    (158,.auto retry),
    (159,.guard Outcome.full 249 (search 169 [(f 1118,3)]) (search 249)),
    (169,.guard withMei 229 (search 184) (search 247)),
    (184,.menu [search 210,search 226]),
    (210,.auto (toPc 6429 0 [mark 829,mark 27,(f 1118,0)])),
    (226,.auto (toPc 6728 0 [mark 829,mark 828])),
    (247,.auto (toPc 6429 0 [mark 829,(f 1118,0)])),
    (249,.menu [search 251,search 900]),
    (251,.menu [search 253,search 598]),
    (253,visit 822 256),
    (256,.auto (search 259 [mark 822])),
    (259,.guard (on 201 0) 264 retry (search 264)),
    (264,.guard (.bin .and (on 201) (on 208 0)) 274 retry (search 274)),
    (274,.guard (.bin .and (on 201) (on 208)) 596 (search 332) retry),
    (332,.menu [toPc 6428 490 [mark 25,(f 1121,-140),(f 1122,-20),mark 1123,(f 1124,0)] (some true),retry]),
    (490,.menu [retry,join 826,retry]),
    (598,visit 823 601),
    (601,.auto (search 628 [mark 823])),
    (628,.menu [join 834,search 803]),
    (803,.guard (on 303) 828 retry (search 849)),
    (849,.menu [join 835,retry]),
    (900,.guard Outcome.rooms 903 retry (search 903)),
    (903,.menu [search 905,search 1093]),
    (905,visit 824 912),
    (912,.auto (search 916 [mark 824])),
    (916,.guard (on 128 0) 929 retry (search 1058)),
    (1058,.menu [join 827,retry]),
    (1093,visit 825 1096),
    (1096,.auto (search 1121 [mark 825])),
    (1121,.guard (on 500) 1131 (search 1139) (search 1131)),
    (1131,.guard (on 500 0) 1347 (search 1139) retry),
    (1139,.menu [join 832,search 1174]),
    (1174,.guard (on 630) 1344 (search 1179) retry),
    (1179,.menu [search 1198,retry]),
    (1198,.guard (on 21 0) 1329 (join 833) (search 1329)),
    (1329,.guard (on 21) 1340 (join 833) retry),
    (1348,.auto (search 1356 [(f 1118,3)])),
    (1356,.guard withMei 1358 (day 6728) (search 1362)),
    (1362,.guard (on 22) 1391 (search 1369) (search 1391)),
    (1391,.guard (on 22 0) 1419 (search 1398) (toPc 6429 0 [(f 1118,0)]))] ++
  localize 6428 ([1369,1398].map fun pc =>
    (pc,.menu [toPc 6429 0 [(f 1118,0)],toPc 6429 0 [mark 26,(f 1118,0)]]))

private def morning (sc date weekday : Nat) :=
  toPc sc 7 [(f 1108,0),(f 1109,4),(f 1110,date),(f 1111,weekday),mark 1112] (some true)

/-- Both versions of the bakery visit join at F29 even with no orb.
Keep the debit symbolic so the initial inventory has no finite cutoff. -/
private def bakery (d : Day) (start splitPc : Nat) : Graph :=
  let go := fun pc => toPc d.scene pc
  let meet := go d.meet
  localize d.scene [
    (start,.guard (.bin .and (.bin .eq (.read (g 2)) (.lit 1))
      (.bin .eq (.read (g 32)) (.lit 0))) splitPc (go d.gate) meet),
    (d.gate,.guard positive d.empty (go (d.flag-1)) meet),
    (d.flag-1,.guard (.bin .eq (.read (g 32)) (.lit 0)) (d.flag+3)
      (go d.flag) (toPc d.scene d.meet)),
    (d.flag,.write (g 32) (.lit 1)),
    (d.flag+1,.write (g 0) (.bin .sub (.read (g 0)) (.lit 1))),
    (d.flag+2,.auto (toPc d.scene d.meet [] (some true))),
    (d.meet,.write (f 29) (.lit 1))]

def eve : Graph :=
  let game := day 6430
  localize 6429 [
    (0,.auto (morning 6429 29 2)),
    (7,.guard (on 26) 204 (toPc 6429 117) game),
    (201,.auto game)] ++ bakery first 117 183 ++
  localize 6728 [
    (0,.auto (toPc 6728 24 [(f 1118,0)])),
    (24,.guard (on 24) 46 (day 6729) (toPc 6728 182)),
    (182,.menu [toPc 6729 0 [mark 28],day 6729])] ++
  localize 6729 [
    (0,.auto (morning 6729 29 2)),
    (7,.guard (on 24) 12 game (toPc 6729 80)),
    (167,.auto (toPc 6729 169)),
    (169,.guard (on 28 0) 173 (toPc 6729 564) (toPc 6729 447)),
    (447,.menu [toPc 6729 564,toPc 6729 564 [mark 30]]),
    (564,.auto (toPc 6430 0 [(f 1118,0)]))] ++ bakery wish 80 149

private def court (pc : Nat) (xs : Store := []) := toPc 6430 pc xs

/-- A decision tree compiles to shared automatic intervals. In particular
a losing player consumes the slot just as a winning player does. -/
inductive Tree where
  | leaf (out : Edge)
  | fork (pc : Nat) (test : Expr) (miss : Nat) (yes no : Tree)

def Tree.entry : Tree → Edge
  | .leaf x => x
  | .fork pc .. => court pc

def Tree.blocks : Tree → Graph
  | .leaf _ => []
  | .fork pc e j y n =>
    (⟨6430,pc⟩,.guard e j y.entry n.entry) :: (y.blocks ++ n.blocks)

def Tree.resolve (r : Store) : Tree → Edge
  | .leaf x => x
  | .fork _ e _ y n => if e.eval r != 0 then y.resolve r else n.resolve r

def defeat := court 1947 [mark 837]
private def player (pc flag miss : Nat) (result : Edge) (rest : Tree) :=
  Tree.fork pc (on flag) miss (.leaf result) rest

def dispatch : Tree :=
  let loss := Tree.leaf defeat
  let exhausted := Tree.leaf (court 1947)
  let nagisa := Tree.fork 1539 (on 828 0) 1608 loss exhausted
  let akio := player 1304 828 1539 (court 1471) nagisa
  let vacancy := Tree.fork 1140 practice 1252 loss (.fork 1252 (on 27 0) 1608 akio exhausted)
  let late := player 1609 834 1818 (court 1757) (player 1818 835 1947 defeat exhausted)
  player 431 826 603 (court 541) <|
    player 603 827 692 defeat <|
    player 692 831 861 (court 799) <|
    player 861 832 944 (court 1947 [mark 837,(f 1118,0)]) <|
    player 944 833 1136 (court 1074) <|
    .fork 1136 (on 829) 1609 vacancy late

def priority := Expr.bin .and (.bin .and (on 829) (on 830)) (on 610)
def substitution := court 431 [mark 831,(f 829,0),(f 828,0)]

def game : Graph :=
  localize 6430 [
    (0,.auto (morning 6430 30 3)),
    (7,.auto (court 158)),
    (158,.auto (court 326)),
    (326,.guard (on 829) 328 (court 328) (court 328)),
    (328,.guard priority 385 substitution (court 431))] ++ dispatch.blocks

/-- The pass leaves F836 untouched. Shooting sets it. F837 records a
loss, including every non-playable lineup. -/
private def shotBlock (pc gate exitPc : Nat) := localize 6430 [
  (pc,.menu [court gate,court gate [mark 836]]),
  (gate,.guard (on 836 0) exitPc defeat (court 1947))]

def finish : Graph :=
  shotBlock 541 571 602 ++ shotBlock 799 829 860 ++ shotBlock 1074 1103 1135 ++
  shotBlock 1471 1503 1538 ++ shotBlock 1757 1786 1817 ++
  localize 6430 [
    (1947,.guard (on 836) 2109 (court 1981) (court 2109)),
    (1981,.auto (court 2026)),
    (2026,.auto (court 2109)),
    (2109,.guard (on 837) 2112 (day 6445) (toPc 6501 0 [(f 1118,0)]))] ++
  localize 6445 [(0,.auto (toPc 6444 0 [(f 1108,0),(f 1109,5),(f 1110,6),(f 1111,2),mark 1112] (some true)))] ++
  localize 6444 [
    (0,.guard (on 20) 2 (toPc 6444 1) (toPc 6444 121)),
    (121,.guard (on 19) 190 (toPc 6444 122) (toPc 6444 319 [(f 1112,0)])),
    (319,.guard (on 29) 321 (day 7300)
    (toPc 6444 325 [(g 1004,0),(g 1005,0),(g 1006,0)]))]

def matrix := recruitment ++ eve ++ game ++ finish

/-- A finite prefix may end at any cutpoint. Stopping does not authorize
an interrupt followed by a continuation in the same game. -/
inductive Path (graph : Graph) : Point → List (Option Nat) → Point → Prop where
  | nil (a) : Path graph a [] a
  | cons {a b c : Point} {i is} {q : Block} : (a.pos,q) ∈ graph →
      q.next a i = some b → Path graph b is c → Path graph a (i::is) c

def check (p : Program) := matrix.all fun (c,q) => q.check p c

theorem matrix_sound {p : Program} (ok : check p) {a b : Point} {is : List (Option Nat)}
    (path : Path matrix a is b) {s : State} (h : a.atVM s) :
    ∃ ns : List Nat, ns.length = is.length ∧ ∃ t,
      replay p s ((is.zipWith labels ns).flatten) = some t ∧ t.stack = s.stack ∧ b.atVM t := by
  induction path generalizing s with
  | nil => exact ⟨[],rfl,s,rfl,rfl,h⟩
  | cons mem pred _ ih =>
    obtain ⟨m,u,run,stk,fit⟩ := block_sound (List.all_eq_true.mp ok _ mem) h pred
    obtain ⟨ns,len,t,rest,st,hit⟩ := ih fit
    exact ⟨m::ns,by simp [len],t,by simpa [replay_append,run] using rest,st.trans stk,hit⟩

theorem tree_path (r : Store) (q : Tree) (sub : q.blocks ⊆ matrix) :
    ∃ n, Path matrix (q.entry.apply r) (List.replicate n none) ((q.resolve r).apply r) := by
  induction q with
  | leaf => exact ⟨0,.nil _⟩
  | fork pc e j y n iy ino =>
    simp only [Tree.blocks,List.cons_subset] at sub
    by_cases h : e.eval r = 0
    · obtain ⟨m,path⟩ := ino (fun _ mem => sub.2 (List.mem_append_right _ mem))
      exact ⟨m+1,by simpa [Tree.resolve,h,List.replicate_succ] using
        (Path.cons (a := (court pc).apply r) (i := none) sub.1
          (by simp [Block.next,court,toPc,Edge.apply,h]) path)⟩
    · obtain ⟨m,path⟩ := iy (fun _ mem => sub.2 (List.mem_append_left _ mem))
      exact ⟨m+1,by simpa [Tree.resolve,h,List.replicate_succ] using
        (Path.cons (a := (court pc).apply r) (i := none) sub.1
          (by simp [Block.next,court,toPc,Edge.apply,h]) path)⟩

def roster (r : Store) := (if priority.eval r != 0 then substitution else court 431).apply r

def outcome (r : Store) := (dispatch.resolve (roster r).regs).apply (roster r).regs

private theorem inGame {x : Cursor × Block} (h : x ∈ game) : x ∈ matrix :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem dispatch_path (r : Store) :
    ∃ n, Path matrix ⟨⟨6430,326⟩,r⟩ (List.replicate n none) (outcome r) := by
  obtain ⟨m,path⟩ := tree_path (roster r).regs dispatch
    (fun _ mem => inGame (List.mem_append_right _ mem))
  have pre : Path matrix ⟨⟨6430,328⟩,r⟩ (none :: List.replicate m none) (outcome r) :=
    .cons (q := .guard priority 385 substitution (court 431))
      (inGame (List.mem_append_left _ (by simp [localize])))
      (b := roster r) rfl (by
        have eq : roster r = dispatch.entry.apply (roster r).regs := by unfold roster; split <;> rfl
        conv => arg 2; rw [eq]
        exact path)
  refine ⟨m+2,?_⟩
  rw [List.replicate_succ,List.replicate_succ]
  exact .cons (q := .guard (on 829) 328 (court 328) (court 328))
    (inGame (List.mem_append_left _ (by simp [localize]))) (by simp [Block.next]; rfl) pre

/-- For every reachable lineup, determine the physical menu or the
automatic result. If a menu is reached both choices are playable, with
the two distinct destinations certified by the fresh-shot theorem. -/
theorem match_sound {p : Program} (ok : check p) (shotsOK : partner p)
    {names : NameMode} {s : State} (reach : Reachable p {names} s)
    (pos : s.cursor = some ⟨6430,326⟩) :
    ∃ n ns t, replay p s ((List.zipWith labels (List.replicate n none) ns).flatten) = some t ∧
      (outcome s.regs).atVM t ∧
      ((outcome s.regs).pos ∈ shots.map (Cursor.mk 6430) → ∀ b : Bool, ∃ u,
        transition p t (.choose b.toNat) = some u ∧
        GuidanceDispatch.Arrives p
          {dst := {cursor := ⟨if b then 6501 else 6445,0⟩},
           avoid := some ⟨if b then 6445 else 6501,0⟩} u) := by
  obtain ⟨n,path⟩ := dispatch_path s.regs
  obtain ⟨ns,_,t,run,_,fit⟩ := matrix_sound ok path (s := s) ⟨pos,fun _ => rfl⟩
  exact ⟨n,ns,t,run,fit,fun mem b =>
    let ⟨_,hit,eq⟩ := List.mem_map.mp mem
    partner_sound shotsOK (reach.trans (replay_sound run)) (fit.1.trans (congrArg some eq.symm)) hit b⟩

/-- Every positive player test terminating the search is an observation
at stage three. Preserve the predicate as well as the instruction site. -/
def decisions : List (Observation × Bool) :=
  dispatch.blocks.filterMap fun (c,q) => match q with
    | .guard e _ yes _ =>
      let playable := shots.contains yes.dst.pc
      if playable || yes.dst.pc == 1947 then
        some ({cursor := c,scope := some (e,true),stage := 3},playable)
      else none
    | _ => none

def stages (gate yes no : Array Observation) : Bool :=
  let matchesSet := fun (actual : Array Observation) (expected : List Observation) =>
    actual.size == expected.length && expected.all actual.contains
  let arm := fun b => (decisions.filter (·.2 == b)).map fun (o,_) => {o with branch := o.scope}
  matchesSet gate (decisions.map Prod.fst) && matchesSet yes (arm true) && matchesSet no (arm false)

/-- The shot quotient deliberately omits F29, the visit set, and the
order of invitations. The bakery bit is observed only after a pass. -/
def matchKey (k : Slot) :=
  k.bank == .f && ([17,18,27,610].contains k.index || (826 ≤ k.index && k.index ≤ 835))

private def Tree.localTests : Tree → Bool
  | .leaf _ => true
  | .fork _ e _ y n => Ending.readsOnly matchKey e && y.localTests && n.localTests

def Equivalent (r t : Store) := ∀ k, matchKey k → r.read k = t.read k

private theorem Tree.congruent {r t : Store} (h : Equivalent r t) (q : Tree)
    (ok : q.localTests) : q.resolve r = q.resolve t := by
  induction q with
  | leaf => rfl
  | fork pc e j y n iy ino =>
    simp only [localTests,Bool.and_eq_true] at ok
    simp only [resolve,Ending.eval_eq_on_reads h ok.1.1,iy ok.1.2,ino ok.2]

theorem outcome_congr {r t : Store} (h : Equivalent r t) :
    (outcome r).pos = (outcome t).pos := by
  have key : Equivalent (roster r).regs (roster t).regs := by
    intro k mem
    simp only [roster,Edge.apply,Ending.eval_eq_on_reads h (show Ending.readsOnly matchKey priority from by decide),
      Store.read,List.lookup_append]
    cases (if priority.eval t != 0 then substitution else court 431).patch.regs.lookup k
    · exact h k mem
    · rfl
  exact congrArg Edge.dst (Tree.congruent key dispatch (by decide))

/-- The two non-basketball continuations at 6444 belong to earlier
story exits. They are explicit boundaries, not assumed impossible. -/
def exits : List Cursor := [⟨6501,0⟩,⟨7300,0⟩,⟨6444,325⟩,⟨6444,1⟩,⟨6444,122⟩]

def Block.targets (c : Cursor) : Block → List Cursor
  | .auto x => [x.dst]
  | .guard _ _ y n => [y.dst,n.dst]
  | .menu xs => xs.map Edge.dst
  | .write .. => [⟨c.scene,c.pc+1⟩]

def covered (c : Cursor) := exits.contains c || matrix.any (·.1 == c)

set_option maxRecDepth 4096 in
private theorem closed : matrix.all fun (c,q) => (q.targets c).all covered := by decide

private theorem target {a b : Point} {q : Block} {i : Option Nat} (next : q.next a i = some b) :
    b.pos ∈ q.targets a.pos := by
  cases q <;> cases i <;> simp [Block.next] at next
  case menu.some =>
    obtain ⟨x,h,rfl⟩ := next
    exact List.mem_map.mpr ⟨x,List.mem_of_getElem? h,rfl⟩
  all_goals subst b; simp [Block.targets,Edge.apply]
  split <;> simp

theorem continuation {a b : Point} {is : List (Option Nat)} (path : Path matrix a is b)
    (start : covered a.pos) (inside : b.pos ∉ exits) : ∃ q, (b.pos,q) ∈ matrix := by
  induction path with
  | nil =>
    simpa [covered,inside,List.any_eq_true] using start
  | cons mem next _ ih =>
    exact ih (List.all_eq_true.mp (List.all_eq_true.mp closed _ mem) _ (target next)) inside

/-- With the slot vacant, recruitment order has disappeared. Yoshino
overrides either practice route and the explicit Mei answer. Without
him, only an explicit invitation without practice can bring Akio. -/
def vacant (r : Store) :=
  r.read (f 829) = 1 ∧ r.read (f 826) = 0 ∧ r.read (f 827) = 0 ∧
  r.read (f 831) = 0 ∧ r.read (f 832) = 0 ∧ r.read (f 833) = 0

def fallback (r : Store) :=
  if r.read (f 830) = 1 ∧ r.read (f 610) = 1 then court 799
  else if r.read (f 27) = 1 ∨ (r.read (f 17) = 1 ∧ r.read (f 18) = 1) then defeat
  else if r.read (f 828) = 1 then court 1471 else defeat

theorem vacancy_law {r : Store} (h : vacant r)
    (p : r.read (f 27) = 0 ∨ r.read (f 27) = 1)
    (m : r.read (f 828) = 0 ∨ r.read (f 828) = 1) :
    dispatch.resolve (roster r).regs = fallback r := by
  obtain ⟨v,a,b,c,d,e⟩ := h
  simp [roster,priority,on,Expr.eval,truth,v,fallback]
  split <;> simp [dispatch,player,Tree.resolve,practice,on,Expr.eval,truth,
    Edge.apply,substitution,court,toPc,mark,a,b,c,d,e,v]
  · change (if r.read (f 826) = 1 then _ else if r.read (f 827) = 1 then _ else _) = _
    rw [a,b]; rfl
  · rcases p with p|p <;> rcases m with m|m <;> simp [p,m]


/-- All non-playable players set F837. With F836 still clear, the
result sequence takes the loss jump, independently of F29. -/
theorem loss_path (r : Store) (miss : r.read (f 837) = 1) (clear : r.read (f 836) = 0) :
    Path matrix ⟨⟨6430,1947⟩,r⟩ [none,none] ⟨⟨6445,0⟩,r⟩ := by
  have last : Path matrix ⟨⟨6430,2109⟩,r⟩ [none] ⟨⟨6445,0⟩,r⟩ :=
    .cons (q := .guard (on 837) 2112 (day 6445) (toPc 6501 0 [(f 1118,0)]))
      (List.mem_append_right _ (by simp [finish,localize,shotBlock]))
      (by simp [Block.next,on,Expr.eval,miss,truth]; rfl) (.nil _)
  exact .cons (q := .guard (on 836) 2109 (court 1981) (court 2109))
    (List.mem_append_right _ (by simp [finish,localize,shotBlock]))
    (by simp [Block.next,on,Expr.eval,clear,truth]; rfl) last

end Clannad.Verify.Basketball
