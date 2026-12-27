import Clannad.RunMonitor
import Clannad.ReadFlow
import Clannad.Verify.GuidanceDispatch

namespace Clannad.Verify.SubEvent
open GuidanceDispatch (Knows)
open EventNecessity (eval eval_sound)
open Solver ReadFlow

private def f := Slot.mk .f

/-- An uninterrupted play tree. Menus quantify over every legal answer,
including those that expose a different set of internal questions. -/
inductive Rejoins (p : Program) (post : State → Prop) : State → Prop where
  | done {s} : post s → Rejoins p post s
  | auto {s t} : transition p s .advance = some t → Rejoins p post t → Rejoins p post s
  | ask {s c i k os} : s.cursor = some c → p.fetch c = some i → i.op = .menu k os →
      0 < os.size → ∀ next : Nat → State, (∀ a < os.size, transition p s (.choose a) = some (next a)) →
      (∀ a < os.size, Rejoins p post (next a)) → Rejoins p post s

def Frame (keys : List Slot) (s t : State) :=
  t.names = s.names ∧ t.syscomEnabled = s.syscomEnabled ∧
    ∀ k ∉ keys, t.regs.read k = s.regs.read k

private theorem write {keys s t r} (frame : Frame keys s t) (h : Knows r t.regs)
    {k} (mem : k ∈ keys) (v : Int) :
    Frame keys s {t with regs := t.regs.write k v} ∧ Knows ((k,v)::r) (t.regs.write k v) := by
  refine ⟨⟨frame.1,frame.2.1,fun j hj => ?_⟩,fun j n hn => ?_⟩
  · have ne : j ≠ k := by rintro rfl; contradiction
    simp [Store.read_write,ne,frame.2.2 j hj]
  · by_cases eq : j = k <;> simp [List.lookup_cons,eq,beq_false_of_ne,Store.read_write] at hn ⊢
    · exact hn
    · exact h j n hn

@[inline] private def follow (keys : List Slot) (rec : Cursor → List Cursor → Store → Bool)
    (c : Cursor) (ks : List Cursor) (r : Store) : Op → Bool
  | .nar .. | .event .. => rec ⟨c.scene,c.pc+1⟩ ks r
  | .set k e => keys.contains k && (eval r.lookup e).any fun v =>
      rec ⟨c.scene,c.pc+1⟩ ks ((k,v)::r)
  | .menu k os => keys.contains k && 0 < os.size && (List.range os.size).all fun i =>
      rec ⟨c.scene,c.pc+1⟩ ks ((k,i)::r)
  | .go j => rec ⟨c.scene,j⟩ ks r
  | .call sc j => rec ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks) r
  | .ret => match ks with
    | [] => false
    | k :: tail => rec k tail r
  | .test e j =>
    let arm := fun b => rec ⟨c.scene,if b then c.pc+1 else j⟩ ks r
    match eval r.lookup e with
    | some n => arm (n != 0)
    | none => arm true && arm false
  | _ => false

def walk (p : Program) (keys : List Slot) (dst : Cursor) :
    Nat → Cursor → List Cursor → Store → Bool
  | 0, _, _, _ => false
  | n+1, c, ks, r =>
    if c == dst then ks.isEmpty
    else (p.fetch c).any fun i => follow keys (walk p keys dst n) c ks r i.op

private theorem walk_sound {p keys dst n c ks r} {s u : State}
    (ok : walk p keys dst n c ks r) (cur : u.cursor = some c) (stk : u.stack = ks ++ s.stack)
    (frame : Frame keys s u) (h : Knows r u.regs) :
    Rejoins p (fun t => t.cursor = some dst ∧ t.stack = s.stack ∧ Frame keys s t) u := by
  induction n generalizing u c ks r with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · simp_all
      exact .done ⟨cur,stk,frame⟩
    cases fetch : p.fetch c <;> simp only [fetch,Option.any_none,Option.any_some] at ok
    · contradiction
    rename_i i
    have go {d us v} (pass : walk p keys dst n d us v) (t : State)
        (step : transition p u .advance = some t) (pos : t.cursor = some d)
        (stack : t.stack = us ++ s.stack) (fr : Frame keys s t) (reg : Knows v t.regs) :=
      Rejoins.auto step (ih pass pos stack fr reg)
    cases op : i.op <;> simp [op,follow] at ok
    case ret =>
      cases ks with
      | nil => contradiction
      | cons k tail =>
        exact go ok {u with cursor := some k,stack := tail ++ s.stack}
          (by simp [transition,cur,fetch,op,execute,stk]) rfl rfl frame h
    case menu k os =>
      refine .ask cur fetch op ok.1.2
        (fun a => {u with cursor := some ⟨c.scene,c.pc+1⟩,regs := u.regs.write k a})
        (by intro a ha; simp [transition,cur,fetch,op,execute,guard,ha]) fun a ha => ?_
      obtain ⟨fr,reg⟩ := write frame h ok.1.1 a
      exact ih (ok.2 a ha) rfl stk fr reg
    case set k e =>
      cases val : eval r.lookup e <;> simp [val] at ok
      rename_i v
      obtain ⟨mem,pass⟩ := ok
      obtain ⟨fr,reg⟩ := write frame h mem v
      exact go pass {u with cursor := some ⟨c.scene,c.pc+1⟩,regs := u.regs.write k v}
        (by simp [transition,cur,fetch,op,execute,eval_sound h val]) rfl stk fr reg
    case test e j =>
      let d := Cursor.mk c.scene (if e.eval u.regs = 0 then j else c.pc+1)
      have pass : walk p keys dst n d ks r := by
        split at ok
        · rename_i bound
          unfold d; rw [eval_sound h bound]
          exact ok
        · simp at ok
          unfold d
          split <;> simp [ok]
      exact go pass {u with cursor := some d}
        (by simp [transition,cur,fetch,op,execute,d]; split <;> simp [*]) rfl stk frame h
    all_goals
      have step : ∃ t, transition p u .advance = some t ∧
          ∃ d us, walk p keys dst n d us r ∧ t.cursor = some d ∧ t.stack = us ++ s.stack ∧
            Frame keys s t ∧ Knows r t.regs := by
        simp [transition,cur,fetch,op,execute,stk]
        exact ⟨_,_,ok,rfl,rfl,frame,h⟩
      obtain ⟨t,a,d,us,b,x,y,z,w⟩ := step
      exact go b t a x y z w

def reads : Op → List Slot
  | .test e _ | .set _ e => readSlots e
  | _ => []

/-- A scratch register may have an arbitrary incoming value. Even a test
which coincides on two sample values counts as a read here. -/
def raw (k : Slot) (c : Cursor) (op : Op) : Flow Cursor :=
  if (reads op).contains k then .hazard else flow {} k 0 0 c op

private def closed (p : Program) (k : Slot) (tab : Cursor → Summary) :=
  let point := fun sc pc op =>
    let c := Cursor.mk sc pc
    bounded (effect tab (raw k c op)) (tab c)
  GlobalInvariants.checkProgramAt p (fun sc pc i => point sc pc i.op)
    (fun sc b n => (List.range n).all fun j => point sc (b+j) (.nar none))

def dead (p : Program) (g : Graph) (k : Slot) (ends : List Cursor) :=
  let rows := summarize g (raw k)
  let tab := fun c => rows[g.vertex c]!
  (ends.all fun dst => !(tab dst).hazard && !(tab dst).returns) && closed p k tab

def Unread (p : Program) (k : Slot) (dst : Cursor) :=
  ∀ stack, ¬ Exposed (fun c => ((p.fetch c).map (fun i => raw k c i.op)).getD .stop) (dst::stack)

private theorem dead_sound {p g k dst ends} (ok : dead p g k ends) (mem : dst ∈ ends) : Unread p k dst := by
  let rows := summarize g (raw k)
  let tab := fun c => rows[g.vertex c]!
  change ((ends.all fun dst => !(tab dst).hazard && !(tab dst).returns) && closed p k tab) = true at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
  have safe := List.all_eq_true.mp ok.1 dst mem
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at safe
  intro stack
  apply no_exposure (tab := tab)
  · intro c
    cases hit : p.fetch c with
    | none => exact ⟨by simp [effect],by simp [effect]⟩
    | some i =>
      apply bounded_sound
      have h := ok.2; unfold closed at h; dsimp only at h
      refine GlobalInvariants.checkProgramAt_sound h ?_ hit
      intro sc b n q all lo hi line serial
      have atQ := List.all_eq_true.mp all (q-b) (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le lo] at atQ
      exact atQ
  · exact ⟨safe.1,by simp [safe.2]⟩

/-- Local flags may be read again on another day, but only at another
certified interval. Scratch values must die before any subsequent read. -/
structure Episode where
  localFlags : List Slot
  scratch : List Slot
  blocks : List (Cursor × Cursor)

def Episode.keys (q : Episode) := q.localFlags ++ q.scratch

def check (p : Program) (g : Graph) (q : Episode) :=
  q.keys.all (·.bank == .f) &&
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    (reads i.op).all fun k => !q.localFlags.contains k || q.blocks.any (·.1 == ⟨sc,pc⟩))
    (fun _ _ _ => true) &&
  (q.blocks.all fun b => walk p q.keys b.2 600 b.1 [] []) &&
  q.scratch.all fun k => dead p g k (q.blocks.map Prod.snd)

theorem check_sound {p g q} (ok : check p g q) :
    (∀ k ∈ q.keys, k.bank = .f) ∧
    (∀ c i, p.fetch c = some i → ∀ k ∈ reads i.op, k ∈ q.localFlags →
      ∃ dst, (c,dst) ∈ q.blocks) ∧
    ∀ b ∈ q.blocks, (∀ s : State, s.cursor = some b.1 →
      Rejoins p (fun t => t.cursor = some b.2 ∧ t.stack = s.stack ∧ Frame q.keys s t) s) ∧
      ∀ k ∈ q.scratch, Unread p k b.2 := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1.1,?_,fun b mem => ⟨fun s pos => ?_,fun k hk => ?_⟩⟩
  · intro c i hit k haveK localK
    have good := GlobalInvariants.checkProgramAt_sound ok.1.1.2 (by intros; rfl) hit
    have found := List.all_eq_true.mp good k haveK
    simp [localK] at found
    obtain ⟨dst,h⟩ := found
    exact ⟨dst,h⟩
  · exact walk_sound (ok.1.2 b mem) pos rfl ⟨rfl,rfl,fun _ _ => rfl⟩ (by simp [Knows])
  · exact dead_sound (ok.2 k hk) (List.mem_map.mpr ⟨b,mem,rfl⟩)

private def region (sc : Nat) (starts : List Nat) (dst : Nat) : List (Cursor × Cursor) :=
  starts.map fun pc => (⟨sc,pc⟩,⟨sc,dst⟩)

/-- Start after the May 2 gate. F800 is the retry counter. -/
def teacher : Episode :=
  ⟨[f 141,f 142,f 143],[f 1089,f 800],region 1503 [343,466,471,479] 484⟩

/-- The external Tomoyo gates are outside the intervals. The last block
accounts for the extra F816 dialogue in Kyou's scene. -/
def comedy : Episode :=
  ⟨[f 813,f 816,f 1112],[f 1089],
    region 422 [51] 68 ++ region 423 [102,120,162,172] 214 ++
    region 424 [66,108,118,133,149,174,193,227,267] 310 ++ region 3424 [60] 76⟩

/-- Check the April 19 call itself, independently of which lunch menu
offered it. F503 is used in three short dialogue variations on the next visit. -/
def referenceRoom : Episode :=
  ⟨[f 503],[],region 419 [133] 134 ++ region 5421 [50,53] 55 ++
    region 5421 [65,68] 70 ++ region 5421 [179,182] 185⟩

def hallway : Episode := ⟨[],[f 1089],region 426 [105] 217⟩

/-- The walk-alone scope includes the true arm of 0425:27 (F838 = 0).
No prior contact or rumor bit is required. -/
def alone (p : Program) :=
  [0,1].all fun i => GuidanceDispatch.check p ⟨426,105⟩ (some i) [(f 838,0)] []
    {dst := {cursor := ⟨444,76⟩}}

theorem alone_sound {p : Program} {s : State} (ok : alone p)
    (pos : s.cursor = some ⟨426,105⟩) (solo : s.regs.read (f 838) = 0)
    {i : Nat} (arm : i ∈ [0,1]) :
    ∃ t, transition p s (.choose i) = some t ∧
      GuidanceDispatch.Arrives p {dst := {cursor := ⟨444,76⟩}} t := by
  refine GuidanceDispatch.check_sound (base := s.stack) (List.all_eq_true.mp ok i arm) pos rfl ?_
  intro k v h
  simp [List.lookup_cons] at h
  split at h <;> simp_all

/-- Additional automatic paths use GuidanceDispatch.check_sound. The
May 2 first answer leaves F140 unchanged, so its premise is explicit. -/
def bindings (p : Program) : List (Nat × Nat × Nat × Episode × Bool) :=
  [(1503,1063,343,teacher,
    GuidanceDispatch.check p ⟨1502,286⟩ (some 0) [(f 140,0)] []
      {dst := {cursor := ⟨1503,343⟩}, action := .choose 0} &&
    GuidanceDispatch.check p ⟨1502,286⟩ (some 1) [] []
      {dst := {cursor := ⟨1503,639⟩}, avoid := some ⟨1503,343⟩}),
   (422,141,51,comedy,true),
   (418,456,204,referenceRoom,
    (atLine p 419 393).toOption == some ⟨419,133⟩ &&
    (p.fetch ⟨419,133⟩).map Instr.op == some (.call 5419 0) &&
    GuidanceDispatch.check p ⟨419,133⟩ none [] [] {dst := {cursor := ⟨419,134⟩}}),
   (426,271,105,hallway,
    (sourceGuard p {scene := "seen0425.ss",line := 27,taken := true}).toOption ==
      some (.bin .eq (.read (f 838)) (.lit 0),true) &&
    (atLine p 444 164).toOption == some ⟨444,76⟩ && alone p)]

namespace Book

def joinPoint : Cursor := ⟨420,127⟩
private def g := Slot.mk .g
def effects := [f 1089,g 120,g 123,g 102]

private def localOp (sc pc : Nat) : Op → Bool
  | .nar .. | .event .. => true
  | .menu k _ => k == f 1089
  | .set k _ => sc == 555 && effects.contains k
  | .go j | .test _ j => sc == 555 || (119 ≤ j && j ≤ 127)
  | .call target j => sc == 420 && pc == 126 && target == 555 && j == 0
  | .ret => sc == 555
  | _ => false

private def regionOp (sc pc : Nat) (i : Instr) :=
  if sc == 555 || (sc == 420 && 119 ≤ pc && pc < 127) then localOp sc pc i.op else true

def frameCheck (p : Program) (graph : Graph) :=
  GlobalInvariants.checkProgramAt p regionOp (fun _ _ _ => true) &&
  dead p graph (f 1089) [joinPoint]

/-- Stop on the first return, allowing arbitrarily many restarts but no
interrupts. The player can choose to keep restarting forever. -/
inductive Play (p : Program) (s : State) : State → Prop where
  | start : Play p s s
  | move {u v a} : Play p s u → u.cursor ≠ some joinPoint → a ≠ .interrupt →
      transition p u a = some v → Play p s v

private def Inside (s t : State) :=
  ∃ c, t.cursor = some c ∧
    ((c.scene = 420 ∧ 119 ≤ c.pc ∧ c.pc ≤ 127 ∧ t.stack = s.stack) ∨
      (c.scene = 555 ∧ t.stack = joinPoint :: s.stack))

private theorem move {p : Program} {s u v : State} {a}
    (scan : GlobalInvariants.checkProgramAt p regionOp (fun _ _ _ => true))
    (inside : Inside s u) (fr : Frame effects s u) (away : u.cursor ≠ some joinPoint)
    (auto : a ≠ .interrupt) (step : transition p u a = some v) :
    Inside s v ∧ Frame effects s v := by
  obtain ⟨⟨sc,pc⟩,pos,whereAt⟩ := inside
  cases hit : p.fetch ⟨sc,pc⟩ <;> simp [transition,pos,hit] at step
  rename_i ins
  simp [pos,joinPoint] at away
  simp only at whereAt
  have ok := GlobalInvariants.checkProgramAt_sound scan (by intros; simp [regionOp,localOp]) hit
  have active : (sc == 555 || (sc == 420 && 119 ≤ pc && pc < 127)) = true := by
    simp; omega
  simp only [regionOp,active,↓reduceIte] at ok
  have wr (k : Slot) (mem : k ∈ effects) (n : Int) :
      Frame effects s {u with regs := u.regs.write k n} :=
    (write fr (r := []) (by simp [Knows]) mem n).1
  cases op : ins.op <;> simp [op,localOp] at ok step
  all_goals cases a <;> simp [execute,guard] at step auto
  case ret.advance =>
    have stack : u.stack = joinPoint :: s.stack := by simpa [ok] using whereAt
    simp [stack] at step
    subst v
    exact ⟨by simp [Inside,joinPoint],fr⟩
  case' menu.choose =>
    split at step <;> simp [failure,Alternative.failure] at step
  all_goals subst v
  all_goals try split
  all_goals
    refine ⟨?_,by first | exact fr | exact wr _ (by simp_all [effects]) _⟩
    simp [Inside]
    rcases whereAt with ⟨rfl,lo,hi,stack⟩ | ⟨rfl,stack⟩ <;> simp_all [joinPoint] <;> omega

theorem frame_sound {p graph} {s t : State} (ok : frameCheck p graph)
    (start : s.cursor = some ⟨420,119⟩) (run : Play p s t) :
    Frame effects s t ∧ (t.cursor = some joinPoint →
      t.stack = s.stack ∧ Unread p (f 1089) joinPoint) := by
  obtain ⟨scan,safe⟩ := Bool.and_eq_true_iff.mp ok
  have inv : Inside s t ∧ Frame effects s t := by
    induction run with
    | start => exact ⟨⟨_,start,.inl ⟨rfl,by decide,by decide,rfl⟩⟩,rfl,rfl,fun _ _ => rfl⟩
    | move _ away auto step ih => exact move scan ih.1 ih.2 away auto step
  refine ⟨inv.2,fun hit => ⟨?_,dead_sound safe (by simp)⟩⟩
  simpa [Inside,hit,joinPoint] using inv.1

/-- The history formula at 0420:274 is certified separately. These
earlier detours skip that test entirely. -/
def bypass (c : Cursor) (i : Nat) :=
  (c == ⟨418,262⟩ && i == 0) || (c == ⟨4420,196⟩ && i == 1) || (c == ⟨7100,96⟩ && i == 0)

def entrance : RunMonitor.Spec where
  goal := ⟨420,116⟩
  keys := [1089,632,410,610]
  update h c _ i := {h with missed := h.missed || bypass c i}
  accept h := !h.missed

theorem bypass_sound {p graph e xs s} (ok : RunMonitor.check p graph entrance)
    (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : EventNecessity.Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some ⟨420,116⟩) :
    ∀ a ∈ xs, bypass (a.1.cursor.getD default) a.2 = false := by
  have clean := RunMonitor.check_sound ok entry r names (by simp [entrance]) run pos
  change (!(RunMonitor.history entrance xs).missed) = true at clean
  clear run
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨u,i⟩ := a
    simp [RunMonitor.history,entrance] at clean
    exact List.forall_mem_cons.mpr ⟨clean.2,ih (by simpa [entrance] using clean.1)⟩

/-- On entry to the gamebook or the manga alternative, the next-day
card's Kotomi exclusion is already known. -/
def nextDay : RunMonitor.Spec where
  goal := ⟨420,120⟩
  keys := [1089,410]
  watch c := if c == ⟨420,119⟩ then some (f 410) else none
  update h c v _ := if c == ⟨420,119⟩ then {h with first := v == 0} else h
  accept h := h.first

/-- One attempt, indexed by physical answer, including all ten failures
and The End. The hidden restart menu itself uses HiddenDispatch.book_sound. -/
def stages : List (Nat × List Nat) :=
  [(5,[146,13]),(13,[146,21]),(21,[37,146]),(37,[50,146]),(50,[60,146]),
   (60,[146,78]),(78,[105,83]),(83,[146,146,146]),(105,[146,118]),(118,[146,134])]

private def grant (p : Program) :=
  let code : List (Nat × Op) := [
    (135,.test (.bin .eq (.read (g 120)) (.lit 0)) 138),
    (136,.set (g 120) (.lit 1)),
    (137,.set (g 123) (.bin .add (.read (g 123)) (.lit 1))),
    (138,.test (.bin .eq (.read (g 123)) (.lit 21)) 140),
    (139,.set (g 102) (.lit 1))]
  code.all (fun (pc,op) => (p.fetch ⟨555,pc⟩).map Instr.op == some op) &&
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    sc != 555 || match i.op with
      | .set .. => code.any (·.1 == pc)
      | .go j | .test _ j => (j < 135 || j ≥ 140) || pc == 135
      | _ => true) (fun _ _ _ => true)

private def leg (p : Program) (src : Cursor) (pick : Option Nat) (stack : List Cursor) (dst : Cursor) :=
  GuidanceDispatch.check p src pick [] stack
    {dst := {cursor := dst}, avoid := some ⟨555,135⟩}

def dispatch (p : Program) :=
  grant p &&
  (p.fetch ⟨420,116⟩).map Instr.op == some (.test (.bin .eq (.read (f 810)) (.lit 1)) 127) &&
  leg p ⟨420,117⟩ none [] ⟨420,119⟩ &&
  leg p ⟨420,119⟩ (some 0) [] joinPoint &&
  leg p ⟨420,119⟩ (some 1) [] ⟨555,5⟩ &&
  leg p ⟨555,140⟩ none [joinPoint] joinPoint &&
  GuidanceDispatch.check p joinPoint none [(f 410,0)] []
    {dst := {cursor := ⟨421,2⟩,scope := some (.bin .eq (.read (f 410)) (.lit 1),false)}} &&
  stages.all fun (pc,ds) =>
    (match (p.fetch ⟨555,pc⟩).map Instr.op with
      | some (.menu _ os) => os.size == ds.length
      | _ => false) &&
    ds.enum.all fun (i,dst) => leg p ⟨555,pc⟩ (some i) [] ⟨555,dst⟩

theorem stage_sound {p : Program} {s : State} {pc ds i dst}
    (ok : dispatch p) (stage : (pc,ds) ∈ stages) (arm : (i,dst) ∈ ds.enum)
    (pos : s.cursor = some ⟨555,pc⟩) :
    ∃ t, transition p s (.choose i) = some t ∧
      GuidanceDispatch.Arrives p {dst := {cursor := ⟨555,dst⟩}, avoid := some ⟨555,135⟩} t := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ stage
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ arm
  exact GuidanceDispatch.check_sound (base := s.stack) pass pos rfl (by simp [Knows])

end Book
end Clannad.Verify.SubEvent
