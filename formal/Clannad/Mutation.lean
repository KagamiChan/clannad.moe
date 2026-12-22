import Clannad.ProgramIndex
import Clannad.Semantics

namespace Clannad

/-- All explicit instructions satisfy the predicate. Packed leaves contain only narration. -/
def Code.checkExplicit (test : Instr → Bool) : Code → Bool
  | .flat rows => rows.all test
  | .narration .. => true
  | .branch _ l r => l.checkExplicit test && r.checkExplicit test

theorem Code.checkExplicit_sound {code : Code} {test : Instr → Bool} {pc : Nat} {ins : Instr}
    (passed : code.checkExplicit test = true)
    (nar : ∀ line serial, test ⟨line,.nar (some serial)⟩ = true)
    (fetched : code.fetch pc = some ins) : test ins = true := by
  induction code generalizing pc with
  | flat rows =>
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

namespace Mutation

abbrev clearFlag : Slot := ⟨.g,1⟩
abbrev mode : Slot := ⟨.g,1007⟩

private def replaceClear (i : Instr) : Instr :=
  if i.line == 713 && i.op == .set clearFlag (.lit 1) then ⟨713,.set clearFlag (.lit 0)⟩ else i

private def changeScene : Code → Code
  | .flat rows => .flat (rows.map replaceClear)
  | .branch n l r => .branch n (changeScene l) (changeScene r)
  | block@(.narration ..) => block

def blockClear (p : Program) : Program :=
  {p with sceneTable := p.sceneList.map fun sc =>
    if sc.id == 6514 then {sc with stream := changeScene sc.stream} else sc}

def mutant := blockClear Generated.program

def allowed : Op → Bool
  | .set r e => r != mode && (r != clearFlag || e == .lit 0)
  | .menu r _ | .nameCheck r .. | .dialog r => r != mode && r != clearFlag
  | .call scene _ | .jump scene _ => scene != 6800
  | _ => true

private def auditScene (sc : Scene) : Bool :=
  sc.id == 6514 || sc.stream.checkExplicit (fun i => allowed i.op)

private theorem list_all_split {α : Type} {l : List α} {p : α → Bool} (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private theorem baseAudit0 :
    (Generated.program.sceneList.take 53).all auditScene = true := by decide +kernel

private theorem baseAudit1 :
    ((Generated.program.sceneList.drop 53).take 53).all auditScene = true := by decide +kernel

private theorem baseAudit2 :
    ((Generated.program.sceneList.drop 106).take 53).all auditScene = true := by decide +kernel

private theorem baseAudit3 :
    (Generated.program.sceneList.drop 159).all auditScene = true := by decide +kernel

private theorem baseAudited :
    Generated.program.sceneList.all auditScene = true := by
  refine list_all_split 53 baseAudit0 (list_all_split 53 baseAudit1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 baseAudit2 ?_
  rw [List.drop_drop]
  exact baseAudit3

private theorem mutated6514 :
    (changeScene Generated.scene6514.stream).checkExplicit (fun i => allowed i.op) = true := by
  decide +kernel

theorem blockClear_checkExplicit {p : Program} {test : Instr → Bool}
    (other : ∀ sc ∈ p.sceneList, sc.id ≠ 6514 → sc.stream.checkExplicit test = true)
    (mutated : ∀ sc ∈ p.sceneList, sc.id = 6514 → (changeScene sc.stream).checkExplicit test = true) :
    (blockClear p).checkExplicit test = true := by
  simp only [Program.checkExplicit, blockClear, Program.sceneList, SceneTable.ofList,
    List.all_eq_true, List.mem_map]
  rintro _ ⟨sc, hmem, rfl⟩
  by_cases h : sc.id = 6514
  · simpa [h] using mutated sc hmem h
  · simpa [h] using other sc hmem h

theorem audited : mutant.checkExplicit (fun i => allowed i.op) = true := by
  apply blockClear_checkExplicit
  · intro sc hmem hne
    have h := List.all_eq_true.mp baseAudited sc hmem
    simp [auditScene, hne] at h
    exact h
  · intro sc hmem hid
    have heq : sc = Generated.scene6514 :=
      scene_eq_of_id_eq_of_sorted Generated.program_sorted hmem Generated.scene6514_mem hid
    subst heq
    exact mutated6514

end Mutation
end Clannad
