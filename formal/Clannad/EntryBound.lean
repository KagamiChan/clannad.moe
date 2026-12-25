import Clannad.NameReplay
import Clannad.GlobalInvariants

namespace Clannad.EntryBound
open GlobalInvariants

/-- A returning helper inherits its continuation's credit. A terminal suffix
shadows the continuation and can spend its unit only on the designated flag. -/
inductive Zone where
  | free
  | only (flag : Nat)
  | helper
  deriving DecidableEq

structure Packing where
  flags : List Nat
  helpers : List Nat
  cuts : List (Nat × Nat × Nat)

variable (d : Packing)

def zone (sc pc : Nat) : Zone :=
  if sc ∈ d.helpers then .helper else
  match d.cuts.lookup sc with
  | none => .free
  | some (start,f) => if start ≤ pc then .only f else .free

def credit (r : Store) (rest : Int) : Zone → Int
  | .free => 1
  | .helper => rest
  | .only f => if f ∈ d.flags ∧ r.read ⟨.g,f⟩ = 1 then 0 else 1

def reserve (r : Store) : List Cursor → Int
  | [] => 0
  | c :: cs => credit d r (reserve r cs) (zone d c.scene c.pc)

def potential (s : State) : Int :=
  flagSum d.flags s.regs + reserve d s.regs (s.cursor.toList ++ s.stack)

def tracked (r : Slot) : Bool := r.bank == .g && d.flags.contains r.index

def localOk (sc pc : Nat) (i : Instr) : Bool :=
  let z := zone d sc pc
  match i.op with
  | .set r e => !tracked d r || (decide (z = .only r.index) && e == .lit 1)
  | .menu r _ | .dialog r | .nameCheck r .. => !tracked d r
  | .jump t q => decide (z = .free ∨ z = zone d t q)
  | .test _ q | .go q => decide (z = .free ∨ z = zone d sc q)
  | .call t q => decide (z = .free ∨ zone d t q = .helper)
  | .ret => decide (z = .free ∨ z = .helper)
  | _ => true

def valid (p : Program) : Bool :=
  checkProgramAt p (localOk d) (fun _ _ _ => true)

private theorem bounds (r : Store) (cs : List Cursor) :
    0 ≤ reserve d r cs ∧ reserve d r cs ≤ 1 := by
  induction cs with
  | nil => exact ⟨Int.le_refl _, by simp [reserve]⟩
  | cons c cs ih =>
    rw [reserve]
    cases zone d c.scene c.pc <;> first | exact ih | simp [credit] <;> split <;> decide

private theorem forward (sc pc : Nat) :
    zone d sc pc = .free ∨ zone d sc pc = zone d sc (pc+1) := by
  unfold zone
  split
  · exact .inr rfl
  · cases d.cuts.lookup sc with
    | none => exact .inl rfl
    | some x => by_cases h : x.1 ≤ pc <;> simp [h, Nat.le_succ_of_le]

private theorem untracked {k : Slot} (h : tracked d k = false) :
    ∀ f ∈ d.flags, k ≠ ⟨.g,f⟩ := by
  rintro f hf rfl
  simp [tracked, hf] at h

private theorem write_reserve (r : Store) (k : Slot) (v : Int)
    (ok : tracked d k = false ∨ v = 1) (cs : List Cursor) :
    reserve d (r.write k v) cs ≤ reserve d r cs := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons c cs ih =>
    rw [reserve, reserve]
    cases zone d c.scene c.pc with
    | helper => exact ih
    | free => exact Int.le_refl _
    | only f =>
      simp only [credit, Store.read_write]
      split
      · subst k
        rcases ok with h | rfl
        · have hn : f ∉ d.flags := fun hf => untracked d h f hf rfl
          simp [hn]
        · by_cases hf : f ∈ d.flags <;> simp [hf] <;> split <;> decide
      · exact Int.le_refl _

structure Certified (p : Program) : Prop where
  distinct : d.flags.Nodup
  progress : ∀ f ∈ d.flags, isMonotoneSlot ⟨.g,f⟩ = true
  mode : tracked d p.mode = false
  code : valid d p = true

private theorem execute_bound {p : Program} {s t : State} {c : Cursor} {a : Action} {i : Instr}
    (cert : Certified d p)
    (bin : ∀ f ∈ d.flags, s.regs.read ⟨.g,f⟩ = 0 ∨ s.regs.read ⟨.g,f⟩ = 1)
    (cur : s.cursor = some c) (ok : localOk d c.scene c.pc i = true)
    (run : execute p s c i.op a = some t) :
    potential d t ≤ potential d s := by
  have reset : potential d (title p s) ≤ potential d s := by
    simp [potential, title, reserve, flagSum_titleUpdate (untracked d cert.mode), flagSum_persistent]
    have := (bounds d s.regs (s.cursor.toList ++ s.stack)).1
    omega
  have move {sc pc : Nat} {sys : Bool}
      (h : zone d c.scene c.pc = .free ∨ zone d c.scene c.pc = zone d sc pc) :
      potential d {s with cursor := some ⟨sc,pc⟩, syscomEnabled := sys} ≤ potential d s := by
    simp [potential, cur]
    apply Int.add_le_add_left
    rcases h with h | h
    · have hb := (bounds d s.regs (⟨sc,pc⟩ :: s.stack)).2
      rw [reserve, reserve, h]
      exact hb
    · rw [reserve, reserve, h]; exact Int.le_refl _
  have next := forward d c.scene c.pc
  have write {k : Slot} {v : Int}
      (hw : tracked d k = false ∨ (zone d c.scene c.pc = .only k.index ∧ v = 1)) :
      potential d {s with cursor := some {c with pc := c.pc + 1}, regs := s.regs.write k v}
        ≤ potential d s := by
    by_cases hk : tracked d k = false
    · refine Int.le_trans ?_ (move (sys := s.syscomEnabled) next)
      simp only [potential, flagSum_write_of_not_mem (untracked d hk)]
      exact Int.add_le_add_left (write_reserve d _ _ _ (.inl hk) _) _
    obtain ⟨hz,rfl⟩ := hw.resolve_left hk
    obtain ⟨bank,f⟩ := k
    simp [tracked] at hk
    obtain ⟨rfl,hf⟩ := hk
    have hnext := next.resolve_left (by rw [hz]; simp)
    simp only [potential, cur, Option.toList_some, List.cons_append, List.nil_append, reserve,
      flagSum_write_mem cert.distinct hf, ← hnext, hz]
    rcases bin f hf with hb | hb <;> simp [credit, hf, hb, Store.read_write] <;> omega
  refine execute_cases (motive := fun o _ u =>
    localOk d c.scene c.pc ⟨i.line,o⟩ = true → potential d u ≤ potential d s) run
    (set := fun k e h => by
      simp only [localOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at h
      exact write (h.imp_right fun ⟨hz,he⟩ => ⟨hz, by rw [he]; rfl⟩))
    (test := fun _ _ h => by split; exact move next; exact move (of_decide_eq_true h))
    (go := fun _ h => move (of_decide_eq_true h))
    (jump := fun _ _ h => move (of_decide_eq_true h))
    (call := fun id q h => by
      simp only [localOk, decide_eq_true_eq] at h
      simp [potential, cur]
      apply Int.add_le_add_left
      rcases h with h | h
      · conv => rhs; rw [reserve, h]
        exact (bounds d _ _).2
      · rw [reserve, h]
        change reserve d s.regs ({c with pc := c.pc + 1} :: s.stack) ≤ _
        rcases next with hn | hn
        · conv => rhs; rw [reserve, hn]
          exact (bounds d _ _).2
        · rw [reserve, reserve, hn]; exact Int.le_refl _)
    (ret := fun h => by
      simp only [localOk, decide_eq_true_eq] at h
      cases hs : s.stack with
      | nil => exact reset
      | cons x xs =>
        simp [potential, cur, hs]
        apply Int.add_le_add_left
        conv => rhs; rw [reserve]
        rcases h with h | h <;> rw [h]
        · exact (bounds d _ _).2
        · exact Int.le_refl _)
    (returnmenu := fun _ => reset)
    (narInterrupt := fun _ _ _ => reset)
    (menuInterrupt := fun _ _ _ _ => reset)
    (menuChoose := fun _ _ _ _ h => write (.inl (Bool.not_eq_true' _ |>.mp h)))
    (syscom := fun _ _ => move next)
    (narAdvance := fun _ _ => move next)
    (event := fun _ _ => move next)
    (dialog := fun _ _ h => write (.inl (Bool.not_eq_true' _ |>.mp h)))
    (nameCheck := fun _ _ _ _ _ h => write (.inl (Bool.not_eq_true' _ |>.mp h)))
    ok
/-- Bellman inequality on legal edges. Only a title entry costs one. -/
theorem edge {p : Program} (cert : Certified d p) {s t : State} {a : Action}
    (bin : ∀ f ∈ d.flags, s.regs.read ⟨.g,f⟩ = 0 ∨ s.regs.read ⟨.g,f⟩ = 1)
    (run : transition p s a = some t) :
    potential d t ≤ potential d s + (if entry a then 1 else 0) := by
  cases cur : s.cursor with
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition, cur, hf] at run
    | some i =>
      have h := execute_bound d cert bin cur (checkProgramAt_sound (opOk := localOk d) (narOk := fun _ _ _ => true) cert.code (fun _ _ _ _ _ _ _ _ _ => rfl) hf)
        (a := a) (t := t) (by simpa [transition, cur, hf] using run)
      split <;> omega
  | none =>
    cases a <;> simp [transition, cur, enterTitle, Option.bind_eq_some] at run
    rename_i i
    obtain ⟨e, _, _, rfl⟩ := run
    have h := (bounds d (s.regs.filter (·.1.bank == .g)) [⟨e.scene,0⟩]).2
    have := (bounds d s.regs s.stack).1
    simp [potential, cur, entry, flagSum_persistent]
    omega

/-- Telescoping a feasible potential over an arbitrary replay. -/
theorem telescope {p : Program} {init s t : State} {as : List Action}
    (φ : State → Int) (cost : Action → Bool)
    (step : ∀ {u v a}, Reachable p init u → transition p u a = some v →
      φ v ≤ φ u + (if cost a then 1 else 0))
    (start : Reachable p init s) (run : replay p s as = some t) :
    φ t ≤ φ s + (as.countP cost : Int) := by
  induction as generalizing s with
  | nil => cases run; simp
  | cons a as ih =>
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some.mp run
    have one := step start h
    have more := ih (reachableTrans start (.cons (.act a h) (.refl u))) tail
    cases hc : cost a <;> simp [List.countP_cons, hc] at one ⊢ <;> omega

theorem lower_bound {p : Program} (cert : Certified d p) (mono : checkMonotone p = true)
    {names : NameMode} {t : State} {as : List Action} (run : replay p {names} as = some t) :
    flagSum d.flags t.regs ≤ (as.countP entry : Int) := by
  have h := telescope (potential d) entry (fun hr tr =>
    edge d cert (fun f hf => (checkMonotone_sound mono).2 names hr _ (cert.progress f hf)) tr)
      (.refl _) run
  simp [potential, flagSum_nil, reserve] at h
  have := (bounds d t.regs (t.cursor.toList ++ t.stack)).1
  omega

/-- Each cut starts a suffix with no return to the calling stack. Earlier
instructions in the same scene may return normally. -/
def cuts : List (Nat × Nat × Nat) :=
  [(6514,340,1), (1518,461,2), (2514,1183,3), (3514,1792,4), (4800,92,5),
   (5430,2670,6), (7400,5700,9), (7300,280,15), (7600,3358,12), (7500,2869,13),
   (7200,1075,7), (6802,1988,14), (6803,375,45)]

def routes : Packing where
  flags := cuts.map (·.2.2)
  helpers := [9999,9079,9035,3001,6900,9054]
  cuts := cuts

theorem certified : Certified routes Generated.program where
  distinct := by decide
  progress := by
    have h : routes.flags.all (fun f => isMonotoneSlot ⟨.g,f⟩) = true := by decide
    exact List.all_eq_true.mp h
  mode := by decide
  code := by decide +kernel

/-- Every legal prefix, even inside a scene, pays for all selected flags earned. -/
theorem route_bound {names : NameMode} {t : State} {as : List Action}
    (run : replay Generated.program {names} as = some t) :
    flagSum routes.flags t.regs ≤ (as.countP entry : Int) :=
  lower_bound routes certified generated_checkMonotone run

private def school := routes.flags.take 10

/-- Unlocking AFTER STORY requires at least ten title entries from a fresh save. -/
theorem afterStory_entries {names : NameMode} {t : State} {as : List Action}
    (run : replay Generated.program {names} as = some t)
    (mode : 2 ≤ t.regs.read ⟨.g,1007⟩) : 10 ≤ as.countP entry := by
  have reach := replay_sound run
  have clears := (titleMode_prerequisites reach).2.2.1 mode
  have sub : school.all (fun f => schoolClearFlags.contains f) = true := by decide
  have full : flagSum school t.regs = 10 :=
    flagSum_of_all_one (fun f hf => clears f (List.contains_iff_mem.mp (List.all_eq_true.mp sub f hf)))
  have bound := route_bound run
  have splitSum : ∀ xs ys : List Nat, flagSum (xs ++ ys) t.regs =
      flagSum xs t.regs + flagSum ys t.regs := by
    intro xs ys
    induction xs with
    | nil => simp [flagSum]
    | cons _ _ ih => simp [flagSum, ih, Int.add_assoc]
  change flagSum (school ++ [7,14,45]) t.regs ≤ _ at bound
  rw [splitSum, full] at bound
  have rest := (flagSum_bounds (fs := [7,14,45]) (r := t.regs) (fun f hf =>
    progress_binary reach (certified.progress f (List.mem_append_right school hf :
      f ∈ school ++ [7,14,45])))).1
  omega

/-- The True End title screen additionally requires three distinct paid regions. -/
theorem trueEnd_title_entries {names : NameMode} {t : State} {as : List Action}
    (run : replay Generated.program {names} as = some t)
    (mode : t.regs.read ⟨.g,1007⟩ = 3) : 13 ≤ as.countP entry := by
  have reach := replay_sound run
  obtain ⟨clears, finish⟩ := (titleMode_prerequisites reach).2.2
  obtain ⟨trueEnd, lights⟩ := finish mode
  have orbs := (lightOrbs_at_13_gen generated_checkLightOrbs reach lights).2.2
  have cover : routes.flags.all (fun f =>
      schoolClearFlags.contains f || orbFlags.contains f || f == 45) = true := by decide
  have full : flagSum routes.flags t.regs = 13 := by
    apply flagSum_of_all_one
    intro f hf
    have h := List.all_eq_true.mp cover f hf
    simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    rcases h with (hs | ho) | rfl
    · exact clears (by omega) f hs
    · exact orbs f ho
    · exact trueEnd
  have bound := route_bound run
  omega

/-- A default-name witness attains the bound, which holds for all name modes. -/
def Minimum (goal : State → Prop) (n : Nat) : Prop :=
  (∃ t, Paid {} t n ∧ goal t) ∧
  ∀ (names : NameMode) (t : State) (k : Nat), Paid {names} t k → goal t → n ≤ k

theorem afterStory_minimum : Minimum (fun t => 2 ≤ t.regs.read ⟨.g,1007⟩) 10 := by
  refine ⟨⟨_, school_run, by decide +kernel⟩, ?_⟩
  rintro names t k ⟨as,run,rfl⟩ h
  exact afterStory_entries run h

theorem trueEnd_title_minimum : Minimum (fun t => t.regs.read ⟨.g,1007⟩ = 3) 13 := by
  refine ⟨⟨_, true_run, by decide +kernel⟩, ?_⟩
  rintro names t k ⟨as,run,rfl⟩ h
  exact trueEnd_title_entries run h

/-- Exact cost from a fixed name mode. The lower bound also applies
outside the domain of the finite profile table. -/
def MinimumAt (names : NameMode) (goal : State → Prop) (n : Nat) :=
  (∃ t, Paid {names} t n ∧ goal t) ∧
  ∀ t k, Paid {names} t k → goal t → n ≤ k

theorem profile_count : Generated.program.nameProfiles.size = 202 := by decide +kernel

theorem custom_minima (i : Nat) (valid : i < 202) :
    MinimumAt (.custom i) (fun t => 2 ≤ t.regs.read ⟨.g,1007⟩) 10 ∧
    MinimumAt (.custom i) (fun t => t.regs.read ⟨.g,1007⟩ = 3) 13 := by
  have hi : i < Generated.program.nameProfiles.size := profile_count.symm ▸ valid
  have name : NameReplay.Valid (.custom i) :=
    .inr ⟨i,_,rfl,Array.getElem?_eq_getElem hi⟩
  have school := NameReplay.chain_sound NameReplay.school_ok name
  have winter := NameReplay.chain_sound NameReplay.winter_ok name
  exact ⟨⟨⟨_,school,show 2 ≤ Generated.EntryWitness.state10.regs.read ⟨.g,1007⟩ from by decide +kernel⟩,
          afterStory_minimum.2 _⟩,
         ⟨⟨_,school.trans winter,show Generated.EntryWitness.state13.regs.read ⟨.g,1007⟩ = 3 from by decide +kernel⟩,
          trueEnd_title_minimum.2 _⟩⟩

end Clannad.EntryBound
