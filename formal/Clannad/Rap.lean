import Clannad.Certificate
import Clannad.BatchSyntax
import Clannad.ProgramIndex

namespace Clannad.Rap
open Generated

def choices : List Observation :=
  [⟨⟨414,276⟩,some (.choose 0),none,none,0⟩,⟨⟨414,288⟩,some (.choose 1),none,none,0⟩]

def certificate : Certificate where
  history := [.enter 0] ++ List.replicate 308 .advance ++ [.choose 0] ++
    List.replicate 135 .advance ++ [.choose 0] ++ List.replicate 116 .advance ++
    [.interrupt,.enter 0] ++ List.replicate 306 .advance
  actions := [.choose 0] ++ List.replicate 11 .advance ++ [.choose 1]
  target := { cursor := some ⟨414,289⟩, regs := [
    (⟨.f,1089⟩,1),(⟨.f,1111⟩,1),(⟨.f,1110⟩,14),(⟨.f,1109⟩,4),
    (⟨.g,20⟩,1),(⟨.g,123⟩,1),(⟨.g,101⟩,1)] }

private def historyBlocks : List (Block program) := [
  .single (.enter 0),
  .scene view414 (batch! "a2"),
  .scene view6900 (batch! "a1 n3 a1 n1 a1 n7 a1 n11 a6"),
  .scene view414 (batch! "a4 n2 a2 n6 a1 n6 a3 n6 a1 n4 a1 n6 a1 n8 a1 n5 a1 n14 a1 n6 a1 n3 a1 n1 a6 n11 a1 n5 a1 n6 a1 n7 a1 n5 a1 n4 a1 n2 a1 n2 a1 n1 a1 n10 a1 n26 a1 n32 n32 n8 a2 n19 c0 a1 n9 a2 n6 a4"),
  .scene view415 (batch! "a8 n32 n26 a2 n1 a1"),
  .scene view3415 (batch! "a1 n32 n10 c0 a1 n32 n32 n5 a3"),
  .scene view415 (batch! "a3 n7 a2 n9 a1 n2 a1 n1 a2 n9 a1 n2 a3 i"),
  .single (.enter 0),
  .scene view414 (batch! "a2"),
  .scene view6900 (batch! "a1 n3 a1 n1 a1 n7 a1 n11 a4"),
  .scene view414 (batch! "a4 n2 a2 n6 a1 n6 a3 n6 a1 n4 a1 n6 a1 n8 a1 n5 a1 n14 a1 n6 a1 n3 a1 n1 a6 n11 a1 n5 a1 n6 a1 n7 a1 n5 a1 n4 a1 n2 a1 n2 a1 n1 a1 n10 a1 n26 a1 n32 n32 n8 a2 n19")]

private def startState : State := {
  cursor := some ⟨414,276⟩,
  regs := [
    (⟨.f,1111⟩,1),(⟨.f,1110⟩,14),(⟨.f,1109⟩,4),
    (⟨.g,20⟩,1),(⟨.g,123⟩,1),(⟨.g,101⟩,1)] }

private theorem history_actions :
    historyBlocks.flatMap Block.actions = certificate.history := by decide +kernel

private theorem history_run :
    scriptRun program {names := certificate.names} historyBlocks = some startState := by
  decide +kernel

private theorem visits_ok :
    replayVisits program startState choices certificate.actions = some (certificate.target, []) := by
  decide +kernel

theorem checked : checkCertificate program choices certificate = true :=
  checkCertificate_of_once
    (history_actions ▸ script_replay history_run)
    rfl (by decide) visits_ok

end Clannad.Rap
