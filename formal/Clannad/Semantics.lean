import Clannad.Syntax

namespace Clannad

abbrev Store := List (Slot × Int)

def Store.read (s : Store) (r : Slot) : Int := (s.lookup r).getD 0

def Store.write (s : Store) (r : Slot) (n : Int) : Store :=
  let rest := s.filter (·.1 != r)
  if n == 0 then rest else (r, n) :: rest

theorem Store.lookupFilter (s : Store) (p : Slot → Bool) (k : Slot) :
    (s.filter (p ·.1)).lookup k = if p k then s.lookup k else none := by
  induction s with
  | nil => simp only [List.filter_nil, List.lookup_nil, ite_self]
  | cons pair tail ih =>
    obtain ⟨r,v⟩ := pair
    by_cases eq : k = r
    · subst r; cases h : p k <;>
        simp only [List.filter, h, List.lookup_cons, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ih]
    · cases h : p r <;>
        simp only [List.filter, h, List.lookup_cons, beq_false_of_ne eq, Bool.false_eq_true, ↓reduceIte, ih]

theorem Store.read_write (s : Store) (r k : Slot) (v : Int) :
    (s.write r v).read k = if k = r then v else s.read k := by
  have f := Store.lookupFilter s (· != r) k
  unfold Store.read Store.write
  split
  · rename_i z
    rw [f]
    have zv : v = 0 := eq_of_beq z
    by_cases e : k = r
    · simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none, zv]
    · simp only [e, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
  · simp only [List.lookup_cons, f]
    by_cases e : k = r
    · simp only [e, beq_self_eq_true, ↓reduceIte, Option.getD_some]
    · simp only [e, beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]

theorem Store.read_persistent (s : Store) (i : Nat) :
    Store.read (s.filter (·.1.bank == .g)) ⟨.g,i⟩ = s.read ⟨.g,i⟩ := by
  simpa only [Store.read, beq_self_eq_true, ↓reduceIte] using
    congrArg (·.getD 0) (Store.lookupFilter s (·.bank == .g) ⟨.g,i⟩)

def truth (p : Bool) : Int := if p then 1 else 0

def Expr.eval (s : Store) : Expr → Int
  | .lit n => n
  | .read r => s.read r
  | .bin op a b =>
    let x := a.eval s
    let y := b.eval s
    match op with
    | .add => x+y
    | .sub => x-y
    | .mul => x*y
    | .eq => truth (x == y)
    | .ne => truth (x != y)
    | .lt => truth (x < y)
    | .le => truth (x ≤ y)
    | .gt => truth (x > y)
    | .ge => truth (x ≥ y)
    | .and => truth (x != 0 && y != 0)
    | .or => truth (x != 0 || y != 0)

inductive NameMode where
  | steamDefault
  | custom (profile : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

structure State where
  cursor : Option Cursor := none
  stack : List Cursor := []
  regs : Store := []
  syscomEnabled : Bool := true
  names : NameMode := .steamDefault
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Action where
  | advance | interrupt
  | enter (index : Nat)
  | choose (index : Nat)
  | answer (yes : Bool)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- Each successful promotion redraws the title and rechecks the next threshold. -/
def titleUpdate (p : Program) (regs : Store) : Store :=
  p.promotions.foldl (fun s rule =>
    if rule.guard.eval s != 0 then s.write p.mode rule.mode else s) regs

def title (p : Program) (s : State) : State :=
  { names := s.names, regs := titleUpdate p (s.regs.filter (·.1.bank == .g)) }

def Program.fetch (p : Program) (c : Cursor) : Option Instr := do
  let scene ← p.sceneList.find? (·.id == c.scene)
  scene.stream.fetch c.pc

private def Program.fetchFlat (p : Program) (c : Cursor) : Option Instr := do
  let fs ← p.sceneTable.findFlat? c.scene
  fs.fetch c.pc

@[csimp] theorem Program.fetch_eq_fetchFlat : Program.fetch = Program.fetchFlat := by
  funext p c
  unfold Program.fetch Program.fetchFlat
  have hfind := p.sceneTable.findFlat?_eq_find c.scene
  change (p.sceneTable.findFlat? c.scene).map (·.scene) = p.sceneList.find? (·.id == c.scene) at hfind
  rw [← hfind]
  cases h : p.sceneTable.findFlat? c.scene with
  | none => rfl
  | some fs =>
    simp only [Option.map_some', Option.bind_some, FlatScene.fetch]
    exact (fs.fetch_eq c.pc).symm

/-- All explicit instructions satisfy the predicate. Packed leaves contain only narration. -/
def Code.checkExplicit (test : Instr → Bool) : Code → Bool
  | .flat rows => rows.toList.all test
  | .narration .. => true
  | .branch _ l r => l.checkExplicit test && r.checkExplicit test

theorem Code.checkExplicit_sound {code : Code} {test : Instr → Bool} {pc : Nat} {ins : Instr}
    (passed : code.checkExplicit test = true)
    (nar : ∀ line serial, test ⟨line,.nar (some serial)⟩ = true)
    (fetched : code.fetch pc = some ins) : test ins = true := by
  induction code generalizing pc with
  | flat rows =>
    rw [Code.checkExplicit, Array.all_toList] at passed
    exact Array.all_eq_true_iff_forall_mem.mp passed ins (Array.mem_of_getElem? fetched)
  | narration n lines serials =>
    simp only [Code.fetch] at fetched
    split at fetched
    · cases fetched; apply nar
    · contradiction
  | branch k l r il ir =>
    simp only [Code.checkExplicit, Bool.and_eq_true] at passed
    obtain ⟨hl,hr⟩ := passed
    simp only [Code.fetch] at fetched
    split at fetched
    · exact il hl fetched
    · exact ir hr fetched

def Program.checkExplicit (p : Program) (test : Instr → Bool) : Bool :=
  p.sceneList.all fun sc => sc.stream.checkExplicit test

theorem Program.checkExplicit_sound {p : Program} {test : Instr → Bool} {c : Cursor} {i : Instr}
    (passed : p.checkExplicit test = true)
    (nar : ∀ line serial, test ⟨line,.nar (some serial)⟩ = true)
    (fetched : p.fetch c = some i) : test i = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    apply Code.checkExplicit_sound (List.all_eq_true.mp passed sc (List.mem_of_find?_eq_some hs)) nar
    simpa [hs] using fetched

def enterTitle (p : Program) (s : State) (action : Action) : Option State := do
  let .enter i := action | none
  let entry ← p.entries[i]?
  guard (entry.guard.eval s.regs != 0)
  return { names := s.names, cursor := some ⟨entry.scene, 0⟩,
           regs := s.regs.filter (·.1.bank == .g) }

def execute (p : Program) (s : State) (c : Cursor) (op : Op) (action : Action) : Option State := do
  let next : Cursor := { c with pc := c.pc + 1 }
  let advance := { s with cursor := some next }
  let write := fun r n => { advance with regs := s.regs.write r n }
  match op, action with
  | .set r e, .advance => return write r (e.eval s.regs)
  | .test e pc, .advance => return if e.eval s.regs != 0 then advance
      else { s with cursor := some { c with pc } }
  | .go pc, .advance => return { s with cursor := some { c with pc } }
  | .jump id pc, .advance => return { s with cursor := some ⟨id, pc⟩ }
  | .call id pc, .advance => return { s with cursor := some ⟨id, pc⟩, stack := next :: s.stack }
  | .ret, .advance =>
    match s.stack with
    | [] => return title p s
    | dest :: rest => return { s with cursor := some dest, stack := rest }
  | .returnmenu, .advance => return title p s
  | .nar _, .interrupt | .menu .., .interrupt =>
    guard s.syscomEnabled
    return title p s
  | .menu r options, .choose i => guard (i < options.size); return write r i
  | .syscom on, .advance => return { advance with syscomEnabled := on }
  | .nar _, .advance | .event _, .advance => return advance
  | .dialog r, .answer b => return write r (truth b)
  | .nameCheck r i d, .advance =>
    match s.names with
    | .steamDefault => return write r (truth d)
    | .custom index =>
      let bits ← p.nameProfiles[index]?
      return write r (truth (bits.testBit i))
  | _, _ => none

/-- Inversion lemma exposing only the 15 reachable `(Op, Action)` pairs of `execute`. -/
theorem execute_cases {p : Program} {s t : State} {c : Cursor} {op : Op} {action : Action}
    {motive : Op → Action → State → Prop}
    (ok : execute p s c op action = some t)
    (set : ∀ (r : Slot) (e : Expr),
      motive (.set r e) .advance
        { s with cursor := some { c with pc := c.pc + 1 }, regs := s.regs.write r (e.eval s.regs) })
    (test : ∀ (e : Expr) (pc : Nat),
      motive (.test e pc) .advance
        (if e.eval s.regs != 0 then { s with cursor := some { c with pc := c.pc + 1 } }
         else { s with cursor := some { c with pc } }))
    (go : ∀ (pc : Nat),
      motive (.go pc) .advance { s with cursor := some { c with pc } })
    (jump : ∀ (id pc : Nat),
      motive (.jump id pc) .advance { s with cursor := some ⟨id, pc⟩ })
    (call : ∀ (id pc : Nat),
      motive (.call id pc) .advance
        { s with cursor := some ⟨id, pc⟩, stack := { c with pc := c.pc + 1 } :: s.stack })
    (ret :
      motive .ret .advance
        (match s.stack with
         | [] => title p s
         | dest :: rest => { s with cursor := some dest, stack := rest }))
    (returnmenu :
      motive .returnmenu .advance (title p s))
    (narInterrupt : ∀ (serial : Option Nat), s.syscomEnabled = true →
      motive (.nar serial) .interrupt (title p s))
    (menuInterrupt : ∀ (r : Slot) (options : Array Choice), s.syscomEnabled = true →
      motive (.menu r options) .interrupt (title p s))
    (menuChoose : ∀ (r : Slot) (options : Array Choice) (i : Nat), i < options.size →
      motive (.menu r options) (.choose i)
        { s with cursor := some { c with pc := c.pc + 1 }, regs := s.regs.write r i })
    (syscom : ∀ (on : Bool),
      motive (.syscom on) .advance
        { s with cursor := some { c with pc := c.pc + 1 }, syscomEnabled := on })
    (narAdvance : ∀ (serial : Option Nat),
      motive (.nar serial) .advance { s with cursor := some { c with pc := c.pc + 1 } })
    (event : ∀ (cue : Cue),
      motive (.event cue) .advance { s with cursor := some { c with pc := c.pc + 1 } })
    (dialog : ∀ (r : Slot) (b : Bool),
      motive (.dialog r) (.answer b)
        { s with cursor := some { c with pc := c.pc + 1 }, regs := s.regs.write r (truth b) })
    (nameCheck : ∀ (r : Slot) (i : Nat) (d : Bool) (b : Bool),
      (s.names = .steamDefault ∧ b = d ∨
       ∃ index bits, s.names = .custom index ∧ p.nameProfiles[index]? = some bits ∧ b = bits.testBit i) →
      motive (.nameCheck r i d) .advance
        { s with cursor := some { c with pc := c.pc + 1 }, regs := s.regs.write r (truth b) }) :
    motive op action t := by
  cases op <;> cases action <;>
    simp only [execute, Option.pure_def, Option.bind_eq_bind, Option.bind, guard] at ok <;>
    try contradiction
  · cases ok; exact set _ _
  · cases ok; exact test _ _
  · cases ok; exact go _
  · cases ok; exact jump _ _
  · cases ok; exact call _ _
  · cases hstk : s.stack with
    | nil =>
      rw [hstk] at ok
      cases ok
      simpa only [hstk] using ret
    | cons dest rest =>
      rw [hstk] at ok
      cases ok
      simpa only [hstk] using ret
  · cases ok; exact returnmenu
  · cases ok; exact narAdvance _
  · cases hsys : s.syscomEnabled
    · simp only [hsys, Bool.false_eq_true, ↓reduceIte, failure] at ok; contradiction
    · simp only [hsys, ↓reduceIte] at ok; cases ok; exact narInterrupt _ hsys
  · cases hsys : s.syscomEnabled
    · simp only [hsys, Bool.false_eq_true, ↓reduceIte, failure] at ok; contradiction
    · simp only [hsys, ↓reduceIte] at ok; cases ok; exact menuInterrupt _ _ hsys
  · rename_i r options i
    by_cases hlt : i < options.size
    · simp only [hlt, ↓reduceIte] at ok; cases ok; exact menuChoose r options i hlt
    · simp only [hlt, ↓reduceIte, failure] at ok; contradiction
  · cases ok; exact syscom _
  · cases ok; exact event _
  · cases ok; exact dialog _ _
  · cases hnames : s.names with
    | steamDefault =>
      simp only [hnames] at ok
      cases ok
      simpa only [hnames] using nameCheck _ _ _ _ (Or.inl ⟨hnames, rfl⟩)
    | custom index =>
      simp only [hnames] at ok
      cases hbits : p.nameProfiles[index]? with
      | none => simp only [hbits] at ok; contradiction
      | some bits =>
        simp only [hbits] at ok
        cases ok
        simpa only [hnames] using nameCheck _ _ _ _ (Or.inr ⟨index, bits, hnames, hbits, rfl⟩)

/-- Partial one-step semantics. An action is legal precisely when this returns a state. -/
def transition (p : Program) (s : State) (action : Action) : Option State := do
  let some c := s.cursor | enterTitle p s action
  execute p s c (← p.fetch c).op action

inductive Step (p : Program) (s t : State) : Prop where
  | act (a : Action) (ok : transition p s a = some t) : Step p s t

inductive Reachable (p : Program) : State → State → Prop where
  | refl (s) : Reachable p s s
  | cons {s t u : State} : Step p s t → Reachable p t u → Reachable p s u

/-- A property preserved by every step holds at the end of a reachable path. -/
theorem Reachable.invariant {p : Program} {s t : State} {P : State → Prop}
    (reach : Reachable p s t) (step : ∀ s t, Step p s t → P s → P t) (init : P s) :
    P t := by
  induction reach with
  | refl => exact init
  | cons one rest ih => exact ih (step _ _ one init)

end Clannad
