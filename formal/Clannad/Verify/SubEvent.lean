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

end Clannad.Verify.SubEvent
