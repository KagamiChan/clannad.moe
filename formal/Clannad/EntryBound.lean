import Clannad.GlobalInvariants

namespace Clannad.EntryBound
open GlobalInvariants

/-- A scene can still earn any one selected flag, only a particular one, or none.
A call suspends the caller's credit and must enter a zero-credit scene. -/
inductive Zone where
  | free
  | only (flag : Nat)
  | dead
  deriving DecidableEq

structure Packing where
  flags : List Nat
  zone : Nat → Zone

variable (d : Packing)

def credit (r : Store) : Zone → Int
  | .free => 1
  | .dead => 0
  | .only f => if f ∈ d.flags ∧ r.read ⟨.g,f⟩ = 1 then 0 else 1

def reserve (r : Store) : List Cursor → Int
  | [] => 0
  | c :: cs => credit d r (d.zone c.scene) + reserve r cs

def potential (s : State) : Int :=
  flagSum d.flags s.regs + reserve d s.regs s.stack +
    (s.cursor.map (fun c => credit d s.regs (d.zone c.scene))).getD 0

def tracked (r : Slot) : Bool := r.bank == .g && d.flags.contains r.index

def localOk (z : Zone) : Op → Bool
  | .set r e => !tracked d r || (decide (z = .only r.index) && e == .lit 1)
  | .menu r _ | .dialog r | .nameCheck r .. => !tracked d r
  | .jump t _ => decide (z = .free ∨ d.zone t = .dead ∨ z = d.zone t)
  | .call t _ => decide (d.zone t = .dead)
  | _ => true

def valid (p : Program) : Bool :=
  p.sceneList.all fun sc => sc.stream.checkExplicit (fun i => localOk d (d.zone sc.id) i.op)

private theorem fetched {p : Program} (ok : valid d p = true) {c : Cursor} {i : Instr}
    (h : p.fetch c = some i) : localOk d (d.zone c.scene) i.op = true := by
  unfold Program.fetch at h
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at h
  | some sc =>
    have he := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq he
    have row := List.all_eq_true.mp ok sc (List.mem_of_find?_eq_some hs)
    rw [← hid]
    exact Code.checkExplicit_sound (test := fun i => localOk d (d.zone sc.id) i.op)
      row (fun _ _ => rfl) (by simpa [hs] using h : sc.stream.fetch c.pc = some i)

private theorem bounds (r : Store) (z : Zone) : 0 ≤ credit d r z ∧ credit d r z ≤ 1 := by
  cases z <;> simp [credit] <;> split <;> decide

private theorem nonneg (r : Store) (cs : List Cursor) : 0 ≤ reserve d r cs := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons c cs ih => exact Int.add_nonneg (bounds d r (d.zone c.scene)).1 ih

private theorem untracked {k : Slot} (h : tracked d k = false) :
    ∀ f ∈ d.flags, k ≠ ⟨.g,f⟩ := by
  rintro f hf rfl
  simp [tracked, hf] at h

private theorem write_credit (r : Store) (k : Slot) (v : Int)
    (ok : tracked d k = false ∨ v = 1) (z : Zone) :
    credit d (r.write k v) z ≤ credit d r z := by
  cases z with
  | only f =>
    simp only [credit, Store.read_write]
    split
    · rename_i eq
      subst k
      rcases ok with h | rfl
      · have hn : f ∉ d.flags := fun hf => untracked d h f hf rfl
        simp [hn]
      · by_cases hf : f ∈ d.flags <;> simp [hf] <;> split <;> decide
    · exact Int.le_refl _
  | _ => exact Int.le_refl _

private theorem write_reserve (r : Store) (k : Slot) (v : Int)
    (ok : tracked d k = false ∨ v = 1) (cs : List Cursor) :
    reserve d (r.write k v) cs ≤ reserve d r cs := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons c cs ih => exact Int.add_le_add (write_credit d r k v ok (d.zone c.scene)) ih

structure Certified (p : Program) : Prop where
  distinct : d.flags.Nodup
  progress : ∀ f ∈ d.flags, isMonotoneSlot ⟨.g,f⟩ = true
  mode : tracked d p.mode = false
  code : valid d p = true

def entry : Action → Bool
  | .enter _ => true
  | _ => false

private theorem execute_bound {p : Program} {s t : State} {c : Cursor} {a : Action} {op : Op}
    (cert : Certified d p)
    (bin : ∀ f ∈ d.flags, s.regs.read ⟨.g,f⟩ = 0 ∨ s.regs.read ⟨.g,f⟩ = 1)
    (cur : s.cursor = some c) (ok : localOk d (d.zone c.scene) op = true)
    (run : execute p s c op a = some t) :
    potential d t ≤ potential d s := by
  have reset : potential d (title p s) ≤ potential d s := by
    simp only [potential, title, reserve, Option.map_none', Option.getD_none,
      flagSum_titleUpdate (untracked d cert.mode), flagSum_persistent, cur, Option.map_some',
      Option.getD_some]
    have := nonneg d s.regs s.stack
    have := (bounds d s.regs (d.zone c.scene)).1
    omega
  have same {pc : Nat} {sys : Bool} :
      potential d {s with cursor := some ⟨c.scene,pc⟩, syscomEnabled := sys} ≤ potential d s := by
    simp [potential, cur]
  have write {k : Slot} {v : Int}
      (hw : tracked d k = false ∨ (d.zone c.scene = .only k.index ∧ v = 1)) :
      potential d {s with cursor := some {c with pc := c.pc + 1}, regs := s.regs.write k v}
        ≤ potential d s := by
    have hr := write_reserve d s.regs k v (hw.imp_right And.right) s.stack
    simp only [potential, cur, Option.map_some', Option.getD_some]
    by_cases hk : tracked d k = false
    · rw [flagSum_write_of_not_mem (untracked d hk)]
      exact Int.add_le_add (Int.add_le_add_left hr _) (write_credit d _ _ _ (.inl hk) _)
    obtain ⟨hz,rfl⟩ := hw.resolve_left hk
    obtain ⟨bank,f⟩ := k
    simp [tracked] at hk
    obtain ⟨rfl,hf⟩ := hk
    rw [flagSum_write_mem cert.distinct hf, hz]
    rcases bin f hf with hb | hb <;> simp [credit, hf, hb, Store.read_write] <;> omega
  refine execute_cases (motive := fun o _ u =>
    localOk d (d.zone c.scene) o = true → potential d u ≤ potential d s) run
    (set := fun k e h => by
      simp only [localOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at h
      exact write (h.imp_right fun ⟨hz,he⟩ => ⟨hz, by rw [he]; rfl⟩))
    (test := fun _ _ _ => by split <;> exact same)
    (go := fun _ _ => same)
    (jump := fun id _ h => by
      simp only [localOk, decide_eq_true_eq] at h
      simp only [potential, cur, Option.map_some', Option.getD_some]
      apply Int.add_le_add_left
      rcases h with h | h | h
      · rw [h]; exact (bounds d _ _).2
      · rw [h]; exact (bounds d _ _).1
      · rw [h]; exact Int.le_refl _)
    (call := fun id _ h => by
      simp only [localOk, decide_eq_true_eq] at h
      simp [potential, cur, reserve, h, credit]
      omega)
    (ret := fun _ => by
      cases hs : s.stack with
      | nil => exact reset
      | cons x xs =>
        simp [potential, cur, hs, reserve]
        have := (bounds d s.regs (d.zone c.scene)).1
        omega)
    (returnmenu := fun _ => reset)
    (narInterrupt := fun _ _ _ => reset)
    (menuInterrupt := fun _ _ _ _ => reset)
    (menuChoose := fun _ _ _ _ h => write (.inl (Bool.not_eq_true' _ |>.mp h)))
    (syscom := fun _ _ => same)
    (narAdvance := fun _ _ => same)
    (event := fun _ _ => same)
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
      have h := execute_bound d cert bin cur (fetched d cert.code hf)
        (a := a) (t := t) (by simpa [transition, cur, hf] using run)
      split <;> omega
  | none =>
    cases a <;> simp [transition, cur, enterTitle, Option.bind_eq_some] at run
    rename_i i
    obtain ⟨e, _, _, rfl⟩ := run
    simp [potential, cur, entry, reserve, flagSum_persistent]
    have := nonneg d s.regs s.stack
    have := (bounds d (s.regs.filter (·.1.bank == .g)) (d.zone e.scene)).2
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
  simp only [potential, flagSum_nil, reserve, Option.map_none', Option.getD_none,
    Int.zero_add] at h
  have := nonneg d t.regs t.stack
  cases hc : t.cursor with
  | none => simp [hc] at h; omega
  | some c =>
    simp [hc] at h
    have := (bounds d t.regs (d.zone c.scene)).1
    omega

/-- A sparse dual certificate. Writers are singleton regions. The intervals
overapproximate their reverse jump cone and exclude call targets. -/
def writers : List (Nat × Nat) :=
  [(6514,1), (1518,2), (2514,3), (3514,4), (4800,5), (5430,6), (7400,9), (7300,15),
   (7200,7), (6803,45)]

def routes : Packing where
  flags := writers.map Prod.snd
  zone := fun sc =>
    match writers.lookup sc with
    | some f => .only f
    | none =>
      if (414 ≤ sc && sc ≤ 424) || (1426 ≤ sc && sc ≤ 1518) ||
         (2425 ≤ sc && sc ≤ 2514) || (3425 ≤ sc && sc ≤ 3514) ||
         (4424 ≤ sc && sc ≤ 4800) || (5424 ≤ sc && sc ≤ 5430) ||
         (6425 ≤ sc && sc ≤ 6801) then .free else .dead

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

private def school := routes.flags.take 8

/-- Unlocking AFTER STORY requires at least eight title entries from a fresh save. -/
theorem afterStory_entries {names : NameMode} {t : State} {as : List Action}
    (run : replay Generated.program {names} as = some t)
    (mode : 2 ≤ t.regs.read ⟨.g,1007⟩) : 8 ≤ as.countP entry := by
  have reach := replay_sound run
  have clears := (titleMode_prerequisites reach).2.2.1 mode
  have sub : school.all (fun f => schoolClearFlags.contains f) = true := by decide
  have full : flagSum school t.regs = 8 :=
    flagSum_of_all_one (fun f hf => clears f (List.contains_iff_mem.mp (List.all_eq_true.mp sub f hf)))
  have bound := route_bound run
  have splitSum : ∀ xs ys : List Nat, flagSum (xs ++ ys) t.regs =
      flagSum xs t.regs + flagSum ys t.regs := by
    intro xs ys
    induction xs with
    | nil => simp [flagSum]
    | cons _ _ ih => simp [flagSum, ih, Int.add_assoc]
  change flagSum (school ++ [7,45]) t.regs ≤ _ at bound
  rw [splitSum, full] at bound
  have rest := (flagSum_bounds (fs := [7,45]) (r := t.regs) (fun f hf =>
    progress_binary reach (certified.progress f (List.mem_append_right school hf :
      f ∈ school ++ [7,45])))).1
  omega

/-- The True End title screen additionally requires two distinct paid regions. -/
theorem trueEnd_title_entries {names : NameMode} {t : State} {as : List Action}
    (run : replay Generated.program {names} as = some t)
    (mode : t.regs.read ⟨.g,1007⟩ = 3) : 10 ≤ as.countP entry := by
  have reach := replay_sound run
  obtain ⟨clears, finish⟩ := (titleMode_prerequisites reach).2.2
  obtain ⟨trueEnd, lights⟩ := finish mode
  have orbs := (lightOrbs_at_13_gen generated_checkLightOrbs reach lights).2.2
  have cover : routes.flags.all (fun f =>
      schoolClearFlags.contains f || orbFlags.contains f || f == 45) = true := by decide
  have full : flagSum routes.flags t.regs = 10 := by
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

end Clannad.EntryBound
