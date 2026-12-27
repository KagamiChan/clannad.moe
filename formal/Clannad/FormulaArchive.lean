import Clannad.SchoolArchive
import Clannad.FormulaTruth
import Clannad.SkipBypass

namespace Clannad.Verify.FormulaArchive
open FormulaTruth Guide GlobalInvariants

private def flag : Slot := ⟨.f,29⟩
private def slot : Slot := ⟨.g,51⟩
private def guard29 := Expr.bin .eq (.read flag) (.lit 1)
private def save : Cursor := ⟨6514,364⟩
private def seen (x y : Guide.Ref) (e : FormulaEventSet) :=
  e.observed.contains x.nodeId || e.observed.contains y.nodeId

/-- A single watch label denotes either source. The positive and negative
cuts check the same strict prefix at the last instruction of the copy. -/
private def spec (xs : List CardSite) (b : Bool) : SkipBypass.Spec :=
  {menu := "",causes := {},watch := xs.map fun z => {z with id := ""}
   targets := [{cursor := save,scope := some (guard29,b)}]
   keys := [1089,11,9,17,18,26,24,29],priorKeys := [],only := !b}

variable {p : Program} {g : Solver.Graph} {s t : State} {m : Choices} {es : FormulaEvents}
  {a : Action} {c : Cursor} {xs : List CardSite} {x y : Guide.Ref}

private def clean (xs : List CardSite) (x y : Guide.Ref) :=
  xs.all fun z => !z.fromSave && (z.id == x.nodeId || z.id == y.nodeId)

private theorem sync (ok : clean xs x y = true) (b : Bool) (ids : List String)
    (h : ids.contains "" = seen x y es.current) :
    (SkipBypass.log (spec xs b) s a m.current ids).contains "" =
      seen x y (collect xs s a m es).current := by
  induction xs generalizing es ids with
  | nil => exact h
  | cons z zs ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at ok
    have eq : ({z with id := ""} : CardSite).matches s a {current := m.current} =
        z.matches s a m := by simp [CardSite.matches,ok.1.1,allowsHistory]
    simp only [SkipBypass.log,spec,List.map_cons,List.foldl_cons,eq,collect]
    apply ih ok.2
    split
    · rcases ok.1.2 with e|e <;> simp [seen,FormulaEvents.record,e]
    · exact h

private theorem play (ok : clean xs x y = true) (run : Run p xs s m es) (b : Bool) :
    ∃ ids, SkipBypass.Play p (spec xs b) s m.current ids ∧ ids.contains "" = seen x y es.current := by
  induction run with
  | start e entry n r mem h =>
    exact ⟨[],.start e entry r n,by simp [seen,FormulaEvents.onEnter]⟩
  | @step s t m h a _ inside step stay ih =>
    obtain ⟨ids,path,agree⟩ := ih
    refine ⟨SkipBypass.log (spec xs b) s a m.current ids,?_,?_⟩
    · have r := SkipBypass.Play.step path inside step stay
      cases pos : s.cursor <;> simp [pos] at inside
      rename_i c
      cases a
      case enter =>
        cases f : p.fetch c <;> simp [transition,pos,f,execute] at step
      all_goals simp only [recordChoice,pos]; try exact r
      all_goals split <;> first | exact r | split <;> exact r
    · have obs := sync (s := s) (a := a) (m := m) (es := h) ok b ids agree
      unfold update
      split
      · split <;> split <;> exact obs
      · exact obs

def checkSave (p : Program) (g : Solver.Graph) (xs : List CardSite) (x y : Guide.Ref) :=
  clean xs x y && SkipBypass.layout p g &&
  [true,false].all fun b => SkipBypass.check p g (spec xs b)

/-- The school's F29 bit exactly represents the observed, prior-qualified
meeting cards when the history snapshot is taken. -/
theorem save_sound (ok : checkSave p g xs x y = true)
    (run : Run p xs s m es) (pos : s.cursor = some save) :
    (s.regs.read flag == 1) = seen x y es.current := by
  simp only [checkSave,Bool.and_eq_true,List.all_eq_true] at ok
  let b := s.regs.read flag == 1
  obtain ⟨ids,path,agree⟩ := play ok.1.1 run b
  have good := (SkipBypass.check_sound ok.1.2 (ok.2 b (by cases b <;> simp)) path).2
    {cursor := save,scope := some (guard29,b)} (by simp [spec]) .advance (by
      simp [Observation.matches,pos,guard29,Expr.eval,truth,b]; split <;> simp_all)
  rw [← agree]
  change b = _
  unfold SkipBypass.valid at good
  cases hb : b <;> simp [spec,hb,bypassChainSatisfied,List.contains_iff_mem] at good ⊢
  · exact good
  · exact good

/-- A session starts at a consistent title and can include any number of
interrupts, declined overwrites and new entries. A fresh game has neither
the archived event nor G51. -/
inductive Session (p : Program) (xs : List CardSite) : State → Choices → FormulaEvents → Prop where
  | start (names : NameMode) (r : Store) (empty : r.read slot ≠ 1) :
      Session p xs {names,regs := r} {} {}
  | step {s t m es a} : Session p xs s m es → transition p s a = some t →
      Session p xs t (recordChoice p m s a) (record p xs s a m es)

/-- Forget the skip log and project the very same choice/event folds.
The more general G51-only initial-store theorem remains available. -/
theorem of_session {q l} (path : SchoolArchive.Session p xs q s m es l) :
    Session p xs s m es := by
  induction path with
  | fresh n => exact .start n [] (by decide)
  | step _ act ih => exact .step ih act

private inductive Phase where
  | free | copying | entry | loading | invalid
  deriving DecidableEq

private def phase (after : Bool) (c : Cursor) : Phase :=
  if after then
    if c.scene == 6800 then
      if c.pc == 0 then .entry else if c.pc ≤ 13 then .loading else .free
    else if [3001,6801,6802,6803,6900,7000,7100,7200,9054,9079,9081,9082,9600,9999].contains c.scene
      then .free else .invalid
  else if c.scene == 6800 then .invalid
  else if c.scene == 6514 && 352 ≤ c.pc && c.pc ≤ 364 then .copying else .free

private def free (af : Bool) (c : Cursor) := phase af c == .free
private def next (c : Cursor) := {c with pc := c.pc+1}

/-- No branch or return may enter the middle of a transfer. -/
private def edges (af : Bool) (c : Cursor) : Op → Bool
  | .call sc pc => free af (next c) && free af ⟨sc,pc⟩
  | .jump sc pc => free af ⟨sc,pc⟩
  | .test _ pc => free af (next c) && free af ⟨c.scene,pc⟩
  | .go pc => free af ⟨c.scene,pc⟩
  | .returnmenu | .ret => true
  | _ => free af (next c)

private def transfer (c : Cursor) (i : Instr) (b : Bool) :=
  (if b then c.scene == 6514 else c.scene == 6800) &&
    (if b then i.line == 738 && i.op == .set ⟨.g,63⟩ (.read ⟨.f,833⟩)
     else i.line == 21 && i.op == .set ⟨.f,833⟩ (.read ⟨.g,63⟩))

private def copy (i : Instr) :=
  (i.op matches .set ..) && i.op.destination != some slot && i.op.destination != some flag

private def line (xs : List CardSite) (af : Bool) (c : Cursor) (i : Instr) :=
  match phase af c with
  | .invalid => true
  | .free =>
    !transfer c i true && !transfer c i false &&
      if c == Cursor.mk 6514 351 then i.op == Op.set slot (.read flag)
      else edges af c i.op && i.op.destination != some slot &&
        (!af || (away xs c && i.op.destination != some flag))
  | .copying => copy i && !af && !transfer c i false && away xs c &&
    if c == save then transfer c i true && free af (next c)
    else !transfer c i true && phase af (next c) == Phase.copying
  | .entry => af && away xs c && !transfer c i true && !transfer c i false &&
    i.op == Op.set flag (.read slot) && phase af (next c) == Phase.loading
  | .loading => copy i && af && !transfer c i true && away xs c &&
    if transfer c i false then free af (next c) else phase af (next c) == Phase.loading

private def lines (xs : List CardSite) (sc pc : Nat) (i : Instr) :=
  [false,true].all fun af => line xs af ⟨sc,pc⟩ i

private def layout (p : Program) (xs : List CardSite) :=
  slot != p.mode && checkProgramAt p (lines xs) fun sc b n =>
    (List.range' b n).all fun pc => lines xs sc pc ⟨0,.nar none⟩

private def Synced (x y : Guide.Ref) (s : State) (es : FormulaEvents) :=
  (s.regs.read slot == 1) = seen x y es.saved

private def Loaded (s : State) (es : FormulaEvents) :=
  s.regs.read flag = s.regs.read slot ∧ es.current = {} ∧ es.loaded = es.saved

private def Data (x y : Guide.Ref) (af : Bool) (s : State) (es : FormulaEvents) : Phase → Prop
  | .invalid => False
  | .free => Synced x y s es ∧ (af = true → Loaded s es)
  | .entry => Synced x y s es ∧ es.current = {}
  | .loading => Synced x y s es ∧ s.regs.read flag = s.regs.read slot ∧ es.current = {}
  | .copying => s.regs.read flag = s.regs.read slot

private def Stack (af : Bool) (s : State) := ∀ d ∈ s.stack, free af d = true

private def Good (x y : Guide.Ref) (af : Bool) (s : State) (es : FormulaEvents) :=
  match s.cursor with
  | none => Synced x y s es
  | some c => Stack af s ∧ Data x y af s es (phase af c)

variable {af : Bool} {i : Instr}

private theorem plain (op : Op) (h : execute p s c op a = some t)
    (edge : edges af c op = true) (keep : op.destination != some slot)
    (protect : af = true → op.destination != some flag)
    (mode : slot ≠ p.mode) (stack : Stack af s) :
    t.regs.read slot = s.regs.read slot ∧
    ∀ d, t.cursor = some d → Stack af t ∧ free af d = true ∧
      (af = true → t.regs.read flag = s.regs.read flag) := by
  have titleEq : (title p s).regs.read slot = s.regs.read slot := by
    unfold title; rw [titleUpdate_read_ne mode]; exact Store.read_persistent _ _
  revert edge keep protect
  apply execute_cases (motive := fun o _ u =>
    edges af c o = true → o.destination != some slot →
    (af = true → o.destination != some flag) →
    u.regs.read slot = s.regs.read slot ∧
    ∀ d, u.cursor = some d → Stack af u ∧ free af d = true ∧
      (af = true → u.regs.read flag = s.regs.read flag)) h
  all_goals intros; rename_i ed wr pr
  all_goals simp only [edges,Op.destination,Bool.and_eq_true,bne_iff_ne,ne_eq,Option.some.injEq] at ed wr pr
  all_goals try exact ⟨titleEq,by simp [title]⟩
  all_goals try exact ⟨rfl,fun _ eq => by cases eq; exact ⟨stack,ed,fun _ => rfl⟩⟩
  case test =>
    split
    · exact ⟨rfl,fun _ eq => by cases eq; exact ⟨stack,ed.1,fun _ => rfl⟩⟩
    · exact ⟨rfl,fun _ eq => by cases eq; exact ⟨stack,ed.2,fun _ => rfl⟩⟩
  case call =>
    refine ⟨rfl,fun _ eq => ?_⟩
    cases eq
    exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e.symm ▸ ed.1) (stack d),ed.2,fun _ => rfl⟩
  case ret =>
    split
    · exact ⟨titleEq,by simp [title]⟩
    · rename_i d ds e
      unfold Stack at stack
      rw [e] at stack
      exact ⟨rfl,fun _ eq => by cases eq; exact ⟨fun j hj => stack j (by simp [hj]),stack d (by simp),fun _ => rfl⟩⟩
  all_goals
    refine ⟨by simp [Store.read_write,Ne.symm wr],fun d eq => ?_⟩
    cases eq
    exact ⟨stack,ed,fun on => by simp [Store.read_write,Ne.symm (pr on)]⟩

private theorem line_ok (ok : layout p xs = true) (fetch : p.fetch c = some i) :
    line xs af c i = true := by
  have h := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 (by
    intro sc b n j hall lo hi l serial
    have v := List.all_eq_true.mp hall j (by simp; omega)
    unfold lines at *
    apply List.all_eq_true.mpr
    intro flag hf
    have k := List.all_eq_true.mp v flag hf
    simp only [line,transfer,copy,Op.destination] at k ⊢
    cases hp : phase flag ⟨sc,j⟩ <;> simp [hp,edges] at k ⊢ <;> exact k) fetch
  exact List.all_eq_true.mp h af (by cases af <;> simp)

private theorem copy_ok (ok : copy i = true) (run : execute p s c i.op a = some t) :
    a = .advance ∧ t.cursor = some (next c) ∧ t.stack = s.stack ∧
    t.regs.read slot = s.regs.read slot ∧ t.regs.read flag = s.regs.read flag := by
  cases op : i.op <;> simp [copy,op,Op.destination] at ok
  cases a <;> simp [op,execute] at run
  subst t
  exact ⟨rfl,rfl,rfl,by simp [Store.read_write,Ne.symm ok.1],by simp [Store.read_write,Ne.symm ok.2]⟩

private theorem move (ok : layout p xs = true) (saved : checkSave p g xs x y = true)
    (path : Run p xs s m es) (pos : s.cursor = some c) (step : transition p s a = some t)
    (good : Good x y af s es) : Good x y af t (record p xs s a m es) := by
  simp only [Good,pos] at good
  obtain ⟨stack,data⟩ := good
  cases fetch : p.fetch c <;> simp [transition,pos,fetch] at step
  rename_i i
  have check := line_ok (af := af) ok fetch
  have transferEq (b : Bool) : schoolTransfer p c b = transfer c i b := by
    simp [schoolTransfer,fetch,transfer]
  cases ph : phase af c <;> simp only [line,ph,Data,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq] at check data
  case free =>
    obtain ⟨⟨ns,nl⟩,op⟩ := check
    split at op
    · rename_i same
      subst c
      cases af <;> simp [phase] at ph
      cases a <;> simp [beq_iff_eq.mp op,execute] at step
      subst t
      change Stack false s ∧ (s.regs.write slot (s.regs.read flag)).read flag =
        (s.regs.write slot (s.regs.read flag)).read slot
      exact ⟨stack,by simp [Store.read_write,show flag ≠ slot by decide]⟩
    · simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at op
      have protect := fun h : af = true => op.2.resolve_left (by simp [h])
      have keep := plain i.op step op.1.1 (bne_iff_ne.mpr op.1.2)
        (fun on => bne_iff_ne.mpr (protect on).2) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1) stack
      have archive : (record p xs s a m es).saved = es.saved := by
        have no (a : Action) (cs : List CardSite) (h : FormulaEvents) : (collect cs s a m h).saved = h.saved := by
          induction cs generalizing h with
          | nil => rfl
          | cons z zs ih =>
            simp only [collect,List.foldl_cons]; split
            · exact ih (h.record z)
            · exact ih h
        unfold record update
        rw [pos]
        cases a <;> simp [transferEq,ns,nl,no,FormulaEvents.onEnter]
      have sync' : Synced x y t (record p xs s a m es) := by
        unfold Synced; rw [archive,keep.1]; exact data.1
      cases cur : t.cursor with
      | none => simpa [Good,cur] using sync'
      | some d =>
        obtain ⟨stk,fr,eq⟩ := keep.2 d cur
        simp only [Good,cur,free,beq_iff_eq] at fr ⊢
        rw [fr]
        refine ⟨stk,sync',fun on => ?_⟩
        have hd := data.2 on
        have old : record p xs s a m es = es := by
          have off := protect on
          cases a <;> simp [record,update,pos,collect_away off.1 pos,transferEq,ns,nl]
          cases op : i.op <;> simp [op,execute] at step
        rw [old]
        exact ⟨(eq on).trans (hd.1.trans keep.1.symm),hd.2⟩
  case copying =>
    obtain ⟨⟨⟨⟨cp,rfl⟩,nl⟩,off⟩,op⟩ := check
    obtain ⟨rfl,cur,stk,hg,hf⟩ := copy_ok cp step
    simp only [Good,cur]
    refine ⟨by simpa [Stack,stk] using stack,?_⟩
    split at op <;> simp only [Bool.and_eq_true,beq_iff_eq] at op
    · rename_i same
      have fr := beq_iff_eq.mp op.2
      rw [fr]
      refine ⟨?_,by simp⟩
      have seenAt := save_sound saved path (pos.trans (congrArg some same))
      simp [Synced,record,update,pos,collect_away off pos,transferEq,nl,op.1,FormulaEvents.transfer,
        hg,← data,seenAt]
    · rw [op.2]; exact hf.trans (data.trans hg.symm)
  case entry =>
    obtain ⟨⟨⟨⟨⟨rfl,off⟩,ns⟩,nl⟩,op⟩,ph'⟩ := check
    cases a <;> simp [op,execute] at step
    subst t
    simp only [Good,next] at *
    rw [ph']
    refine ⟨stack,?_⟩
    simp [Data,Synced,record,update,pos,collect_away off pos,transferEq,ns,nl,
      Store.read_write,show slot ≠ flag by decide,Expr.eval,data.2]
    exact data.1
  case loading =>
    obtain ⟨⟨⟨⟨cp,rfl⟩,ns⟩,off⟩,op⟩ := check
    obtain ⟨rfl,cur,stk,hg,hf⟩ := copy_ok cp step
    simp only [Good,cur]
    refine ⟨by simpa [Stack,stk] using stack,?_⟩
    split at op
    · rename_i load
      rw [beq_iff_eq.mp op]
      simp [Data,Synced,record,update,pos,collect_away off pos,transferEq,ns,load,
        FormulaEvents.transfer,hg,Loaded,data.2.2,hf,data.2.1]
      exact data.1
    · rename_i load
      rw [beq_iff_eq.mp op]
      simp [Data,Synced,record,update,pos,collect_away off pos,transferEq,ns,load,hg,hf,data.2.1,data.2.2]
      exact data.1

private theorem enter (pos : s.cursor = none) (step : transition p s a = some t)
    (old : Synced x y s es) : Run p xs t (recordChoice p m s a) (record p xs s a m es) ∧
      ∃ af, Good x y af t (record p xs s a m es) := by
  have quiet (cs : List CardSite) (u : FormulaEvents) : collect cs s a m u = u := by
    induction cs with
    | nil => rfl
    | cons z zs ih =>
      simp only [collect,List.foldl_cons]
      have no : z.matches s a m = false := by simp [CardSite.matches,Observation.matches,pos]
      rw [no,if_neg (by decide)]
      exact ih
  cases a <;> simp [transition,pos,enterTitle] at step
  rename_i k
  cases entry : p.entries[k]? <;> simp [entry,guard] at step
  rename_i e
  split at step <;> try contradiction
  simp only [Option.bind_some,Option.some_bind,Option.some.injEq] at step
  subst t
  simp only [record,update,pos,quiet,if_true,recordChoice]
  refine ⟨.start e (Array.mem_of_getElem? entry) s.names s.regs m es,?_⟩
  have keep : Store.read (s.regs.filter (·.1.bank == .g)) slot = s.regs.read slot :=
    Store.read_persistent _ _
  by_cases h : e.scene = 6800
  · exact ⟨true,by simp [Good,Stack,phase,h,Data,Synced,keep,FormulaEvents.onEnter]; exact old⟩
  · exact ⟨false,by simp [Good,Stack,phase,h,Data,Synced,keep,FormulaEvents.onEnter]; exact old⟩

private theorem invariant (ok : layout p xs = true) (saved : checkSave p g xs x y = true)
    (path : Session p xs s m es) :
    (s.cursor.isSome = true → Run p xs s m es) ∧ ∃ af, Good x y af s es := by
  induction path with
  | start n r empty => exact ⟨by simp, false,by simp [Good,Synced,seen,empty]⟩
  | @step s t m h a _ step ih =>
    obtain ⟨run,af,good⟩ := ih
    cases pos : s.cursor with
    | none =>
      obtain ⟨path,inv⟩ := enter (m := m) (xs := xs) pos step (by simpa [Good,pos] using good :
        Synced x y s h)
      exact ⟨fun _ => path,inv⟩
    | some d =>
      have inside : s.cursor.isSome = true := by simp [pos]
      refine ⟨fun stay => ?_,af,move ok saved (run inside) pos step good⟩
      have hstep := Run.step (run inside) inside step stay
      cases a <;> try exact hstep
      cases fetch : p.fetch d <;> simp [transition,pos,fetch,execute] at step

def check (p : Program) (g : Solver.Graph) (c : Catalog) (f : ConditionFormula)
    (arms : List (CardSite × Bool)) :=
  let cards := references c f
  match f with
  | .any ⟨[.observed u,.observed v]⟩ =>
    layout p cards && checkSave p g cards u v &&
      arms.all fun (z,b) => free true z.site.cursor && phase false z.site.cursor == Phase.invalid &&
        away cards z.site.cursor && z.site.branch == some (guard29,b)
  | _ => false

/-- Every arm in a real multi-entry play reads the last committed
snapshot, even after intervening runs which declined to overwrite it. -/
theorem check_sound {f : ConditionFormula} {catalog : Catalog} {arms : List (CardSite × Bool)}
    (ok : check p g catalog f arms = true) (path : Session p (references catalog f) s m es)
    {z : CardSite} {b : Bool} (arm : (z,b) ∈ arms) (hit : z.site.matches s .advance = true) :
    evalFormula {collect (earlier (references catalog f) z.site.order) s .advance m es with
      regs := s.regs.filter (·.1.bank == .g)} f = b := by
  unfold check at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i u v
  simp only [Bool.and_eq_true,List.all_eq_true,free,beq_iff_eq] at ok
  obtain ⟨⟨⟨fr,invalid⟩,off⟩,br⟩ := ok.2 _ arm
  obtain ⟨af,good⟩ := (invariant ok.1.1 ok.1.2 path).2
  simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq,br,Option.all_some] at hit
  have pos := hit.1.1.1.1
  rw [earlier_away off pos]
  cases af <;> simp [Good,pos,invalid,fr,Data,Loaded] at good
  obtain ⟨_,sync',eq,cur,load⟩ := good
  have truthEq : (s.regs.read slot == 1) = b := by
    have h := hit.1.2
    rw [br] at h; simp [guard29,Expr.eval,truth,eq] at h
    split at h <;> simp_all
  have value := sync'.symm.trans truthEq
  rw [← value]
  apply Bool.eq_iff_iff.mpr
  rw [evalFormula,Array.any_eq_true']
  simp [evalFormula,cur,load,seen]

end Clannad.Verify.FormulaArchive
