import Clannad.AutoDag
import Clannad.Replay

namespace Clannad.ComboCounter

def score : Slot := ⟨.f,1123⟩
def best : Slot := ⟨.g,1010⟩
def current : Slot := ⟨.g,23⟩
def steam : Slot := ⟨.g,118⟩
def record : Cursor := ⟨9071,99⟩
def entry : Cursor := ⟨9071,84⟩
private def answer : Slot := ⟨.f,1089⟩
private def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

def Auto (p : Program) (s t : State) := ∃ n, replay p s (List.replicate n .advance) = some t

variable {p : Program} {s t u : State} {c d : Cursor} {n : Int}

private theorem Auto.trans (h : Auto p s t) (g : Auto p t u) : Auto p s u := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  exact ⟨i+j,by rw [← List.append_replicate_replicate,replay_append,a,Option.some_bind,b]⟩

private theorem single (h : transition p s .advance = some t) : Auto p s t :=
  ⟨1,by simp [replay,h]⟩

/-- The score helpers branch on animation coordinates. Check both paths,
counting only unit increments and framing all three persistent slots. -/
private def walk (p : Program) (stop : Cursor) : Nat → Cursor → List Cursor → Int → Bool
  | 0, _, _, _ => false
  | fuel+1, atPc, stack, left =>
    if atPc == stop then stack.isEmpty && left == 0 else
    atPc != record && atPc != entry && (p.fetch atPc).any fun i =>
      let go := walk p stop fuel
      let after := next atPc
      match i.op with
      | .nar .. | .event .. | .syscom .. => go after stack left
      | .go j => go {atPc with pc := j} stack left
      | .call sc j => go ⟨sc,j⟩ (after::stack) left
      | .ret => match stack with
        | [] => false
        | r::rs => go r rs left
      | .set k e =>
        if k == score then e == .bin .add (.read score) (.lit 1) && go after stack (left-1)
        else k != best && k != steam &&
          (k == ⟨.f,1121⟩ || k == ⟨.f,1122⟩ || k == ⟨.f,1124⟩ || k == ⟨.g,123⟩ || k == ⟨.g,102⟩) &&
          go after stack left
      | .test _ j => go after stack left && go {atPc with pc := j} stack left
      | _ => false

private def leg (p : Program) (c d : Cursor) (n : Int := 0) :=
  walk p d (AutoDag.weight AutoDag.certificate c + 1) c [] n

private def Effect (p : Program) (s : State) (d : Cursor) (n : Int) (base : List Cursor) :=
  ∃ t, Auto p s t ∧ t.cursor = some d ∧ t.stack = base ∧
    t.regs.read score = s.regs.read score + n ∧ t.regs.read best = s.regs.read best ∧
    t.regs.read current = s.regs.read current ∧ t.regs.read steam = s.regs.read steam

private theorem walk_sound {fuel : Nat} {stack base : List Cursor}
    (ok : walk p d fuel c stack n = true) (cur : s.cursor = some c)
    (stk : s.stack = stack ++ base) : Effect p s d n base := by
  induction fuel generalizing c stack n s with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ok
    split at ok
    · simp_all only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff]
      exact ⟨s,⟨0,rfl⟩,cur,by simpa [ok.1] using stk,by simp [ok.2],rfl,rfl,rfl⟩
    cases f : p.fetch c <;> simp only [f,Option.any_none,Option.any_some,Bool.and_eq_true] at ok
    · simp at ok
    rename_i i
    have pass := ok.2
    suffices ∃ t j ds w, transition p s .advance = some t ∧ t.cursor = some j ∧
        t.stack = ds ++ base ∧ t.regs.read score + w = s.regs.read score + n ∧
        t.regs.read best = s.regs.read best ∧ t.regs.read current = s.regs.read current ∧ t.regs.read steam = s.regs.read steam ∧
        walk p d fuel j ds w = true by
      obtain ⟨t,j,ds,w,step,pos,st,a,b,q,g,go⟩ := this
      obtain ⟨v,r,endPos,rest,x,y,u,z⟩ := ih go pos st
      exact ⟨v,(single step).trans r,endPos,rest,x.trans a,y.trans b,u.trans q,z.trans g⟩
    cases op : i.op <;> simp only [op,Bool.and_eq_true] at pass <;> try contradiction
    all_goals simp only [transition,cur,f,Option.bind_eq_bind,Option.some_bind,op,execute,
      Option.pure_def,Option.some.injEq]
    all_goals try exact ⟨_,_,stack,n,rfl,rfl,stk,rfl,rfl,rfl,rfl,pass⟩
    case call => exact ⟨_,_,_::stack,n,rfl,rfl,by simp [stk,next],rfl,rfl,rfl,rfl,pass⟩
    case ret =>
      cases stack with
      | nil => contradiction
      | cons r rs =>
        simp only [stk,List.cons_append,Option.pure_def,Option.some.injEq]
        exact ⟨_,_,rs,n,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pass⟩
    case test =>
      split
      · exact ⟨_,_,stack,n,rfl,rfl,stk,rfl,rfl,rfl,rfl,pass.1⟩
      · exact ⟨_,_,stack,n,rfl,rfl,stk,rfl,rfl,rfl,rfl,pass.2⟩
    case set k e =>
      split at pass <;> simp at pass
      · rename_i eq
        rw [eq_of_beq eq, pass.1]
        refine ⟨_,_,stack,n-1,rfl,rfl,stk,?_,?_,?_,?_,pass.2⟩ <;>
          simp [Store.read_write,Expr.eval,show best ≠ score by decide,show steam ≠ score by decide,show current ≠ score by decide] <;> omega
      · rename_i ne
        simp at ne
        have diff : current ≠ k := by
          have allowed := pass.1.2
          simp only [or_assoc] at allowed
          rcases allowed with rfl|rfl|rfl|rfl|rfl <;> decide
        refine ⟨_,_,stack,n,rfl,rfl,stk,?_,?_,?_,?_,pass.2⟩ <;>
          simp [Store.read_write,diff,Ne.symm ne,Ne.symm pass.1.1.1,Ne.symm pass.1.1.2]

private theorem leg_sound (ok : leg p c d n = true) (cur : s.cursor = some c) :
    Effect p s d n s.stack := walk_sound ok cur rfl

private def has (p : Program) (c : Cursor) (op : Op) := (p.fetch c).map Instr.op == some op

private theorem branch {e : Expr} {j : Nat}
    (ok : has p c (.test e j) = true) (pos : s.cursor = some c) :
    Auto p s {s with cursor := some (if e.eval s.regs != 0 then next c else {c with pc := j})} := by
  obtain ⟨i,f,h⟩ := Option.map_eq_some.mp (eq_of_beq ok)
  apply single
  simp [transition,pos,f,h,execute,next]
  split <;> rfl

private theorem assign {k : Slot} {e : Expr}
    (ok : has p c (.set k e) = true) (pos : s.cursor = some c) :
    Auto p s {s with cursor := some (next c), regs := s.regs.write k (e.eval s.regs)} := by
  obtain ⟨i,f,h⟩ := Option.map_eq_some.mp (eq_of_beq ok)
  exact single (by simp [transition,pos,f,h,execute,next])

private def helper (pc : Nat) : Cursor := ⟨9071,pc⟩
private def eqLit (k : Slot) (v : Int) : Expr := .bin .eq (.read k) (.lit v)

def counter (p : Program) (flag achievement minimum : Nat) :=
  achievement == steam.index && minimum == 64 &&
  has p entry (.test (.bin .le (.lit minimum) (.read score)) 92) &&
  leg p (helper 85) (helper 86) &&
  has p (helper 86) (.test (eqLit steam 0) 89) &&
  has p (helper 87) (.set steam (.lit 1)) &&
  leg p (helper 88) record && leg p (helper 89) record && leg p (helper 92) record &&
  flag == best.index && has p record (.test (.bin .lt (.read best) (.read score)) 101) &&
  has p (helper 100) (.set best (.read score))

variable {flag achievement minimum : Nat}

/-- Nonzero old achievements are never overwritten, even for non-binary
foreign stores. The threshold precedes the max update in the shared helper. -/
theorem threshold_sound (ok : counter p flag achievement minimum = true)
    (pos : s.cursor = some entry) :
    ∃ t, Auto p s t ∧ t.cursor = some record ∧ t.stack = s.stack ∧
      t.regs.read score = s.regs.read score ∧ t.regs.read best = s.regs.read best ∧
      t.regs.read current = s.regs.read current ∧
      t.regs.read ⟨.g,achievement⟩ =
        (if minimum ≤ s.regs.read score ∧ s.regs.read steam = 0 then 1 else s.regs.read steam) := by
  simp only [counter,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨rfl,_,test,pre,fresh,write,inc,old,miss,_⟩ := ok
  have h := branch test pos
  simp [Expr.eval,truth] at h
  split at h
  · rename_i hit
    obtain ⟨u,a,b,k,x,y,q,z⟩ := leg_sound (s := {s with cursor := some (helper 85)}) pre rfl
    have g := branch fresh b
    simp [eqLit,Expr.eval,truth,z] at g
    split at g
    · rename_i zero
      have w := assign (s := {u with cursor := some (helper 87)}) write rfl
      obtain ⟨t,r,e,l,i,j,wc,m⟩ := leg_sound
        (s := {u with cursor := some (helper 88), regs := u.regs.write steam 1}) inc rfl
      refine ⟨t,(((h.trans a).trans g).trans w).trans r,e,l.trans k,?_,?_,?_,?_⟩ <;>
        simp [i,j,wc,q,m,show current ≠ steam by decide,Store.read_write,show best ≠ steam by decide,show score ≠ steam by decide,
          x,y,hit,zero,show (⟨.g,steam.index⟩ : Slot) = steam by rfl]
    · rename_i nz
      obtain ⟨t,r,e,l,i,j,wc,m⟩ := leg_sound (s := {u with cursor := some (helper 89)}) old rfl
      exact ⟨t,((h.trans a).trans g).trans r,e,l.trans k,by simpa [x] using i,j.trans y,wc.trans q,
        by simpa [nz] using m.trans z⟩
  · rename_i low
    obtain ⟨t,r,e,l,i,j,wc,m⟩ := leg_sound (s := {s with cursor := some (helper 92)}) miss rfl
    exact ⟨t,h.trans r,e,l,by simpa using i,j,wc,by simpa [low] using m⟩

theorem record_sound (ok : counter p flag achievement minimum = true)
    (pos : s.cursor = some record) :
    ∃ t, Auto p s t ∧ t.cursor = some ⟨9071,101⟩ ∧ t.stack = s.stack ∧
      t.regs.read ⟨.g,flag⟩ = max (s.regs.read best) (s.regs.read score) ∧
      t.regs.read current = s.regs.read current ∧
      t.regs.read steam = s.regs.read steam ∧ t.regs.read score = s.regs.read score := by
  simp only [counter,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,test,write⟩ := ok
  have h := branch test pos
  simp [Expr.eval,truth] at h
  split at h
  · rename_i lt
    have w := assign (s := {s with cursor := some (helper 100)}) write rfl
    refine ⟨_,h.trans w,rfl,rfl,?_,?_,?_,?_⟩ <;>
      simp [Store.read_write,Expr.eval,Int.max_eq_right (Int.le_of_lt lt),
        show current ≠ best by decide,show steam ≠ best by decide,show score ≠ best by decide,show (⟨.g,best.index⟩ : Slot) = best by rfl]
  · rename_i ge
    exact ⟨_,h,rfl,rfl,(Int.max_eq_left (show s.regs.read score ≤ s.regs.read best by omega)).symm,rfl,rfl,rfl⟩


abbrev Gate := Cursor × Expr × Cursor

private def gate (pc : Nat) (e : Expr) (stop : Nat) : Gate :=
  (⟨2511,pc⟩,e,⟨2511,stop⟩)

/-- Independent of the guide's group order and of the fetched predicates. -/
def gates : List Gate :=
  [gate 275 (eqLit ⟨.f,223⟩ 1) 303, gate 303 (eqLit ⟨.f,128⟩ 1) 332,
   gate 332 (eqLit ⟨.f,631⟩ 1) 357, gate 357 (eqLit ⟨.f,500⟩ 1) 383,
   gate 383 (eqLit ⟨.f,2⟩ 1) 407,
   gate 407 (.bin .and (eqLit ⟨.f,220⟩ 1) (eqLit ⟨.g,15⟩ 1)) 431]

private def chain (p : Program) (bonus : Int) (finish : Cursor) : Cursor → List Gate → Bool
  | c, [] => leg p c finish
  | c, (pos,e,stop)::gs =>
    c == pos && has p c (.test e stop.pc) && stop.scene == c.scene &&
    leg p (next c) stop bonus && chain p bonus finish stop gs

/-- Each decision is evaluated on the actual store at its test. The list
records each contribution, including zero for a skipped bonus. -/
inductive Through (p : Program) (bonus : Int) : State → List Gate → List Int → State → Prop where
  | endPath {s t} (run : Auto p s t) (same : t.regs.read score = s.regs.read score) :
      Through p bonus s [] [] t
  | gateStep {s u t pos e stop gs ds} (atTest : s.cursor = some pos)
      (test : has p pos (.test e stop.pc) = true)
      (run : Auto p s u) (atStop : u.cursor = some stop)
      (delta : u.regs.read score = s.regs.read score + (if e.eval s.regs != 0 then bonus else 0))
      (rest : Through p bonus u gs ds t) :
      Through p bonus s ((pos,e,stop)::gs) ((if e.eval s.regs != 0 then bonus else 0)::ds) t

private theorem chain_sound {bonus : Int} {gs : List Gate}
    (ok : chain p bonus d c gs = true) (pos : s.cursor = some c) :
    ∃ t ds, Through p bonus s gs ds t ∧ Auto p s t ∧ t.cursor = some d ∧
      t.stack = s.stack ∧ t.regs.read current = s.regs.read current ∧
      t.regs.read score = s.regs.read score + ds.sum := by
  induction gs generalizing s c with
  | nil =>
    obtain ⟨t,r,h,k,x,_,bit,_⟩ := leg_sound (n := 0) (d := d) ok pos
    exact ⟨t,[],.endPath r (by simpa using x),r,h,k,bit,by simpa using x⟩
  | cons g gs ih =>
    obtain ⟨a,e,b⟩ := g
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨rfl,test⟩,sc⟩,add⟩,rest⟩ := ok
    have h := branch test pos
    have step : ∃ u, Auto p s u ∧ u.cursor = some b ∧ u.stack = s.stack ∧
        u.regs.read current = s.regs.read current ∧
        u.regs.read score = s.regs.read score + (if e.eval s.regs != 0 then bonus else 0) := by
      split at h
      · rename_i yes
        obtain ⟨u,r,q,k,x,_,bit,_⟩ := leg_sound (s := {s with cursor := some (next c)}) add rfl
        exact ⟨u,h.trans r,q,k,bit,by simpa [yes] using x⟩
      · rename_i no
        exact ⟨_,h,by simp [← sc],rfl,rfl,by simp [no]⟩
    obtain ⟨u,r,q,k,bit,x⟩ := step
    obtain ⟨t,ds,tr,run,l,m,tailBit,y⟩ := ih rest q
    exact ⟨t,_,.gateStep pos test r q x tr,r.trans run,l,m.trans k,tailBit.trans bit,
      by simp [y,x,Int.add_assoc]⟩


private def choice (p : Program) (c : Cursor) :=
  (p.fetch c).any fun i => match i.op with
    | .menu k opts => k == answer && opts.size == 2
    | _ => false

private def dispatch (p : Program) (menu decline : Cursor) :=
  choice p menu && decline.scene == menu.scene &&
  has p (next menu) (.test (eqLit answer 0) decline.pc) &&
  ((p.fetch decline).any fun i => match i.op with
    | .test e _ => e == eqLit answer 1
    | _ => false)

private theorem dispatch_sound {menu decline : Cursor} (ok : dispatch p menu decline = true)
    (pos : s.cursor = some menu) (take : Bool) :
    ∃ v u, transition p s (.choose (if take then 0 else 1)) = some v ∧ Auto p v u ∧
      u.cursor = some (if take then next (next menu) else next decline) ∧
      u.stack = s.stack ∧ u.regs.read current = s.regs.read current ∧
      u.regs.read score = s.regs.read score := by
  cases f : p.fetch menu <;> cases g : p.fetch decline <;> simp [dispatch,choice,f,g] at ok
  rename_i i j
  obtain ⟨⟨⟨m,sc⟩,test⟩,l⟩ := ok
  cases a : i.op <;> simp [a] at m
  cases b : j.op <;> simp [b] at l
  obtain ⟨rfl,size⟩ := m
  subst_vars
  let v := {s with cursor := some (next menu), regs := s.regs.write answer (if take then 0 else 1)}
  have choose : transition p s (.choose (if take then 0 else 1)) = some v := by
    cases take <;> simp [transition,pos,f,a,execute,size,v,next,guard]
  have h := branch (s := v) test rfl
  cases take
  · have q : Auto p v {v with cursor := some decline} := by
      simpa [eqLit,v,Expr.eval,Store.read_write,truth,next,← sc] using h
    rename_i pc
    have r := branch (s := {v with cursor := some decline}) (j := pc)
      (e := eqLit answer 1) (c := decline) (p := p) (by simp [has,g,b]) rfl
    simp [eqLit,v,Expr.eval,Store.read_write,truth] at r
    exact ⟨v,_,choose,q.trans r,rfl,rfl,by simp [Store.read_write,show current ≠ answer by decide],
      by simp [Store.read_write,show score ≠ answer by decide]⟩
  · simp [eqLit,v,Expr.eval,Store.read_write,truth] at h
    exact ⟨v,_,choose,h,rfl,rfl,by simp [Store.read_write,show current ≠ answer by decide],
      by simp [Store.read_write,show score ≠ answer by decide]⟩



private def decline (m : Cursor) : Cursor :=
  {m with pc := if m.scene == 2511 then 439 else 201}

private def callSite (m : Cursor) (take : Bool) : Cursor :=
  {m with pc := if m.scene == 2511 then (if take then 434 else 443) else (if take then 198 else 205)}

private def first (gs : List Gate) (finish : Cursor) :=
  match gs with
  | [] => finish
  | g::_ => g.1

def pair (p : Program) (m : Cursor) (pick other : Nat) (bonus : Int) (gs : List Gate) :=
  pick == 0 && other == 1 && bonus > 0 &&
  ((m == ⟨2418,175⟩ && gs.isEmpty) || (m == ⟨2511,254⟩ && gs == gates)) &&
  dispatch p m (decline m) &&
  [true,false].all fun take =>
    let finish := callSite m take
    let start := if take then next (next m) else next (decline m)
    let path := if take then gs else []
    let cut := first path finish
    leg p start cut (if take then bonus else 0) &&
    chain p bonus finish cut path && has p finish (.call entry.scene entry.pc)

/-- Both alternatives reach the same max test. The caller frame depends on
the arm. Neither path consumes another input or assumes a particular store. -/
theorem pair_sound {m : Cursor} {pick other : Nat} {bonus : Int} {gs : List Gate}
    (ok : pair p m pick other bonus gs = true)
    (checked : counter p flag achievement minimum = true)
    (pos : s.cursor = some m) (take : Bool) :
    ∃ v u w t ds, transition p s (.choose (if take then pick else other)) = some v ∧
      Auto p v u ∧ u.regs.read score = s.regs.read score + (if take then bonus else 0) ∧
      Through p bonus u (if take then gs else []) ds w ∧ Auto p w t ∧
      Auto p v w ∧ w.cursor = some (callSite m take) ∧ w.regs.read current = s.regs.read current ∧
      Auto p v t ∧ t.cursor = some record ∧ t.stack = next (callSite m take) :: s.stack ∧
      t.regs.read score = s.regs.read score + (if take then bonus else 0) + ds.sum := by
  simp only [pair,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨rfl,rfl,_,_,dispatchOk,paths⟩ := ok
  have path := List.all_eq_true.mp paths take (by cases take <;> simp)
  simp only [Bool.and_eq_true,has,beq_iff_eq] at path
  obtain ⟨⟨pre,bonusPath⟩,call⟩ := path
  obtain ⟨v,a,choose,r,q,k,bit,x⟩ := dispatch_sound dispatchOk pos take
  obtain ⟨u,b,h,l,y,_,bit2,_⟩ := leg_sound pre q
  obtain ⟨w,ds,tr,run,endPos,st,bit3,z⟩ := chain_sound bonusPath h
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp call
  let start := {w with cursor := some entry, stack := next (callSite m take) :: w.stack}
  have push : Auto p w start := single (by simp [transition,endPos,f,op,execute,start,next,entry])
  obtain ⟨t,last,atRecord,stack,same,_⟩ := threshold_sound (s := start) checked rfl
  have tailRun := push.trans last
  exact ⟨v,u,w,t,ds,choose,r.trans b,by rw [y,x],tr,tailRun,
    (r.trans b).trans run,endPos,bit3.trans (bit2.trans bit),
    ((r.trans b).trans run).trans tailRun,atRecord,by simp [stack,start,st,l,k],
    by simp [same,start,z,y,x]⟩



theorem siblings_sound {m : Cursor} {pick other : Nat} {bonus : Int} {gs : List Gate}
    (ok : pair p m pick other bonus gs = true)
    (checked : counter p flag achievement minimum = true) (pos : s.cursor = some m) :
    ∃ a b hit base u w ds,
      transition p s (.choose pick) = some a ∧ transition p s (.choose other) = some b ∧
      Auto p a u ∧ Through p bonus u gs ds w ∧ Auto p w hit ∧ Auto p b base ∧
      hit.cursor = some record ∧ base.cursor = some record ∧
      base.regs.read score = s.regs.read score ∧
      hit.regs.read score - base.regs.read score = bonus + ds.sum := by
  obtain ⟨a,u,w,hit,ds,pickOk,start,_,path,finish,_,_,_,_,h,_,x⟩ := pair_sound ok checked pos true
  obtain ⟨b,_,_,base,_,otherOk,_,_,empty,_,_,_,_,run,q,_,y⟩ := pair_sound ok checked pos false
  cases empty
  exact ⟨a,b,hit,base,u,w,ds,pickOk,otherOk,start,path,finish,run,h,q,
    by simpa using y,by simp at x y; omega⟩

end Clannad.ComboCounter
