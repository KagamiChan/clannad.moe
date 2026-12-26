import Clannad.Verify.PlannerHot
import Clannad.GlobalInvariants

namespace Clannad.Verify.Planner
open GlobalInvariants

/-- Coordinates come from the independently checked VM inventory, not the
planner. A block starts with a zero test, then grants the flag. -/
structure LightBlock where
  gate : Cursor
  finish : Nat
  bypass : Nat
  effect : Award

def lightBlocks : List LightBlock :=
  (orbGainBlocks.map fun b => ⟨⟨b.scene,b.testPc⟩,b.addPc,b.skipTo,⟨b.flag,1⟩⟩) ++
  (orbSpendBlocks.map fun b => ⟨⟨b.scene,b.testPc⟩,b.subPc,b.skipTo,⟨32,-1⟩⟩)

private def opAt (p : Program) (c : Cursor) (o : Op) :=
  (p.fetch c).map Instr.op == some o

private theorem runAt {p : Program} {s : State} {c : Cursor} {op : Op}
    (cur : s.cursor = some c) (ok : opAt p c op = true) :
    transition p s .advance = execute p s c op .advance := by
  cases f : p.fetch c with
  | none => simp [opAt,f] at ok
  | some ins =>
    simp [opAt,f] at ok
    simp [transition,cur,f,ok]

def checkGrant (p : Program) (w : Cursor) (a : Award) :=
  a.orbs == 0 && a.flag != 0 && opAt p w (.set ⟨.g,a.flag⟩ (.lit 1))

/-- A clear-only grant leaves the light counter unchanged, even on repeat. -/
theorem checkGrant_sound {p : Program} {s : State} {w : Cursor} {a : Award}
    (ok : checkGrant p w a = true) (cur : s.cursor = some w) :
    ∃ t, transition p s .advance = some t ∧ t.regs = s.regs.write ⟨.g,a.flag⟩ 1 ∧
      t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩ = a.orbs := by
  simp only [checkGrant,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  rw [runAt cur ok.2]
  simp [execute,Expr.eval,Store.read_write,Ne.symm ok.1.2,ok.1.1]

/-- Achievement bookkeeping may branch, but each branch advances toward
the same light write and cannot affect any low story register. -/
private def forward (pc stop : Nat) : Op → Bool
  | .set k _ => k.bank != .g || 45 < k.index
  | .test _ dest => pc < dest && dest ≤ stop
  | _ => false

private def corridor (p : Program) (scene start stop : Nat) :=
  (List.range' start (stop-start)).all fun pc =>
    (p.fetch ⟨scene,pc⟩).any fun i => forward pc stop i.op

private theorem advance {p : Program} {scene pc stop : Nat} {s : State}
    (cur : s.cursor = some ⟨scene,pc⟩) (lt : pc < stop)
    (ok : (p.fetch ⟨scene,pc⟩).any (fun i => forward pc stop i.op) = true) :
    ∃ t j, transition p s .advance = some t ∧ t.cursor = some ⟨scene,j⟩ ∧ pc < j ∧ j ≤ stop ∧
      ∀ i ≤ 45, t.regs.read ⟨.g,i⟩ = s.regs.read ⟨.g,i⟩ := by
  cases f : p.fetch ⟨scene,pc⟩ with
  | none => simp [f] at ok
  | some ins =>
    cases h : ins.op <;> simp [f,h,forward] at ok
    · rename_i k e
      simp [transition,cur,f,h,execute,lt]
      refine ⟨lt,?_⟩
      intro i hi
      have ne : (⟨.g,i⟩ : Slot) ≠ k := by rintro rfl; simp at ok; omega
      simp [Store.read_write,ne]
    · simp [transition,cur,f,h,execute]
      split <;> simp [ok,lt,ok.1,ok.2] <;> omega

private theorem traverse {p : Program} {scene start stop : Nat}
    (ok : corridor p scene start stop = true) {pc : Nat} {s : State}
    (cur : s.cursor = some ⟨scene,pc⟩) (lo : start ≤ pc) (hi : pc ≤ stop) :
    ∃ n t, replay p s (List.replicate n .advance) = some t ∧ t.cursor = some ⟨scene,stop⟩ ∧ n ≤ stop-pc ∧
      ∀ i ≤ 45, t.regs.read ⟨.g,i⟩ = s.regs.read ⟨.g,i⟩ := by
  by_cases eq : pc = stop
  · exact ⟨0,s,rfl,eq ▸ cur,Nat.zero_le _,fun _ _ => rfl⟩
  have mem : pc ∈ List.range' start (stop-start) := by simp; omega
  obtain ⟨u,j,step,pos,lt,le,frame⟩ := advance cur (by omega) (List.all_eq_true.mp ok pc mem)
  obtain ⟨n,t,run,dst,bound,same⟩ := traverse ok pos (by omega) le
  exact ⟨n+1,t,by simp [List.replicate_succ,replay,step,run],dst,by omega,
    fun i h => (same i h).trans (frame i h)⟩
termination_by stop-pc

def lightValue (delta : Int) : Expr :=
  .bin (if delta = 1 then .add else .sub) (.read ⟨.g,0⟩) (.lit 1)

def checkLight (p : Program) (b : LightBlock) :=
  let flag := Slot.mk .g b.effect.flag
  let pc := b.gate.pc
  let sc := b.gate.scene
  0 < b.effect.flag && b.effect.flag ≤ 45 && (b.effect.orbs == 1 || b.effect.orbs == -1) &&
    pc+2 ≤ b.finish && b.finish < b.bypass &&
    opAt p b.gate (.test (.bin .eq (.read flag) (.lit 0)) b.bypass) &&
    opAt p ⟨sc,pc+1⟩ (.set flag (.lit 1)) &&
    corridor p sc (pc+2) b.finish &&
    opAt p ⟨sc,b.finish⟩ (.set ⟨.g,0⟩ (lightValue b.effect.orbs))

/-- The first visit sets the flag and applies exactly the exported signed
delta. Repeats jump over the entire block with the original store. -/
def Applies (b : LightBlock) (s t : State) : Prop :=
  if s.regs.read ⟨.g,b.effect.flag⟩ = 0 then
    t.cursor = some ⟨b.gate.scene,b.finish+1⟩ ∧
    t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩ = b.effect.orbs ∧
    ∀ i, 0 < i → i ≤ 45 → t.regs.read ⟨.g,i⟩ =
      if i = b.effect.flag then 1 else s.regs.read ⟨.g,i⟩
  else t.cursor = some ⟨b.gate.scene,b.bypass⟩ ∧ t.regs = s.regs

/-- Keep both physical writes and the path length for the persistent card checker. -/
theorem checkLight_first {p : Program} {b : LightBlock} {s : State}
    (ok : checkLight p b = true) (cur : s.cursor = some b.gate)
    (zero : s.regs.read ⟨.g,b.effect.flag⟩ = 0) :
    ∃ u v n t result, transition p s .advance = some u ∧
      u.cursor = some ⟨b.gate.scene,b.gate.pc+1⟩ ∧ u.regs = s.regs ∧
      transition p u .advance = some v ∧ replay p v (List.replicate n .advance) = some t ∧
      n+2 ≤ b.finish-b.gate.pc ∧ t.cursor = some ⟨b.gate.scene,b.finish⟩ ∧
      transition p t .advance = some result ∧ Applies b s result := by
  simp only [checkLight,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,_⟩,sign⟩,le⟩,_⟩,test⟩,grant⟩,path⟩,last⟩ := ok
  let u := {s with cursor := some ⟨b.gate.scene,b.gate.pc+1⟩}
  let v := {s with
    cursor := some ⟨b.gate.scene,b.gate.pc+2⟩
    regs := s.regs.write ⟨.g,b.effect.flag⟩ 1}
  have one : transition p s .advance = some u := by
    rw [runAt cur test]
    simp [execute,Expr.eval,truth,zero,u]
  have two : transition p u .advance = some v := by
    rw [runAt (s := u) rfl grant]
    rfl
  obtain ⟨n,t,run,dst,bound,same⟩ := traverse path (s := v) rfl (Nat.le_refl _) le
  let result := {t with
    cursor := some ⟨b.gate.scene,b.finish+1⟩
    regs := t.regs.write ⟨.g,0⟩ ((lightValue b.effect.orbs).eval t.regs)}
  have finish : transition p t .advance = some result := by
    rw [runAt dst last]
    rfl
  simp only [Applies,zero,if_true]
  refine ⟨u,v,n,t,result,one,rfl,rfl,two,run,by omega,dst,finish,rfl,?_,?_⟩
  · have kept : t.regs.read ⟨.g,0⟩ = s.regs.read ⟨.g,0⟩ := by
      simpa [v,Store.read_write,Nat.ne_of_lt pos] using same 0 (by decide)
    rcases sign with h | h <;> simp [result,Store.read_write,lightValue,h,Expr.eval,kept] <;> omega
  · intro i hi upper
    simp [result,Store.read_write,Ne.symm (Nat.ne_of_lt hi),same i upper,v]
theorem checkLight_sound {p : Program} {b : LightBlock} {s : State}
    (ok : checkLight p b = true) (cur : s.cursor = some b.gate) :
    ∃ n t, replay p s (List.replicate n .advance) = some t ∧ Applies b s t := by
  by_cases zero : s.regs.read ⟨.g,b.effect.flag⟩ = 0
  · obtain ⟨u,v,n,t,result,one,_,_,two,run,_,_,finish,effect⟩ := checkLight_first ok cur zero
    refine ⟨n+1+2,result,?_,effect⟩
    rw [List.replicate_succ,List.replicate_succ,List.replicate_succ']
    simp [replay,one,two,replay_append,run,finish]
  simp only [checkLight,Bool.and_eq_true] at ok
  refine ⟨1,{s with cursor := some ⟨b.gate.scene,b.bypass⟩},?_,by simp [Applies,zero]⟩
  simp [replay,runAt cur ok.1.1.1.2,execute,Expr.eval,truth,zero]

/-- All fourteen gains and both spends satisfy the same law in the shipped VM. -/
theorem lightBlocks_sound {b : LightBlock} (mem : b ∈ lightBlocks) {s : State}
    (cur : s.cursor = some b.gate) :
    ∃ n t, replay Generated.program s (List.replicate n .advance) = some t ∧ Applies b s t := by
  have checked : lightBlocks.all (checkLight Generated.program) = true := by decide +kernel
  exact checkLight_sound (List.all_eq_true.mp checked b mem) cur

end Clannad.Verify.Planner
