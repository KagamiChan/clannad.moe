import Clannad.ProgramIndex
import Clannad.Semantics

namespace Clannad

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
