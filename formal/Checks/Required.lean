import Steam.Goals

open Steam.Required

-- A shortcut to the goal invalidates the alleged requirement.
private def fork : Array Row := #[⟨"menu", #[1, 2]⟩, ⟨"goal", #[]⟩, ⟨"other", #[]⟩]
private def shortcut := fork.set! 2 ⟨"other", #[1]⟩
#guard batch fork (parents fork) 0 "goal" #[("menu",0),("menu",1)] #[("menu",0)]
#guard !batch fork (parents fork) 0 "goal" #[("menu",1)] #[("menu",1)]
#guard !batch shortcut (parents shortcut) 0 "goal" #[("menu",0)] #[("menu",0)]
#guard !batch fork (parents fork) 0 "unreachable" #[("menu",0)] #[("menu",0)]

open Steam Lean in
private def matchesExamples (start : Nat) (samples : Array Json) :=
  checkExamples #[toJson 0,toJson 1,toJson 2] start samples

#guard matchesExamples 1 #[Lean.toJson 1,Lean.toJson 2]
#guard !matchesExamples 1 #[Lean.toJson 1,Lean.toJson 1]
#guard !matchesExamples 2 #[Lean.toJson 1,Lean.toJson 2]

private def detour : Array Row :=
  #[⟨"start", #[1,2]⟩, ⟨"left", #[3]⟩, ⟨"right", #[3]⟩,
    ⟨"join", #[4,5]⟩, ⟨"goal", #[]⟩, ⟨"other", #[]⟩]

private def route : Array Pick := #[("start",0), ("left",0), ("join",0)]
#guard Steam.checkPlanWith detour (parents detour) 0 "goal" route #[("join",0)]
#guard !Steam.checkPlanWith detour (parents detour) 0 "goal" route #[]
#guard !Steam.checkPlanWith detour (parents detour) 0 "goal" route #[("left",0), ("join",0)]
#guard !Steam.checkPlanWith detour (parents detour) 0 "goal" route #[("join",0), ("join",0)]
#guard !Steam.checkPlanWith detour (parents detour) 0 "other" route #[("join",1)]
#guard Steam.checkTargets detour 0 ["goal", "other"]
#guard !Steam.checkTargets detour 0 ["goal"]

-- A valid alternative can retain all mandatory answers and still be longer.
private def shorter := detour.set! 0 ⟨"start", #[1,3]⟩
#guard Steam.checkPlanWith shorter (parents shorter) 0 "goal" #[("start",1),("join",0)] #[("join",0)]
#guard !Steam.checkPlanWith shorter (parents shorter) 0 "goal" route #[("join",0)]
#guard Steam.checkPlanWith detour (parents detour) 0 "goal" #[("start",1),("right",0),("join",0)] #[("join",0)]
#guard Steam.checkPlanWith detour (parents detour) 4 "goal" #[] #[]

-- A second terminal row with the same site can supply the shorter path.
private def splitGoal : Array Row :=
  #[⟨"start", #[1,2]⟩, ⟨"middle", #[3]⟩, ⟨"goal", #[]⟩, ⟨"goal", #[]⟩]
#guard !Steam.checkPlanWith splitGoal (parents splitGoal) 0 "goal" #[("start",0),("middle",0)] #[]
#guard Steam.checkPlanWith splitGoal (parents splitGoal) 0 "goal" #[("start",1)] #[]
#guard !Steam.checkPlanWith splitGoal (parents splitGoal) 0 "goal" #[] #[]

-- Neither edge dominates the exit, but their shared answer label does.
private def diamond : Array Row :=
  #[⟨"fork", #[1,2]⟩, ⟨"shared", #[3]⟩, ⟨"shared", #[4]⟩, ⟨"goal", #[]⟩, ⟨"goal", #[]⟩]
private def viaLeft := #[("fork",0),("shared",0)]
#guard Steam.checkPlanWith diamond (parents diamond) 0 "goal" viaLeft #[("shared",0)]
private def renamed := diamond.set! 2 ⟨"other", #[4]⟩
#guard !Steam.checkPlanWith renamed (parents renamed) 0 "goal" viaLeft #[("shared",0)]

-- A loop cannot supply its own avoiding path. Removing its exit must
-- reject even an empty batch. Missing reverse edges fail closure.
private def loopRows : Array Row := #[⟨"loop", #[0,1]⟩, ⟨"goal", #[]⟩]
#guard batch loopRows (parents loopRows) 0 "goal" #[("loop",0),("loop",1)] #[("loop",1)]
#guard !batch loopRows #[] 0 "goal" #[] #[]
private def trapped := loopRows.set! 0 ⟨"loop", #[0]⟩
#guard !batch trapped (parents trapped) 0 "goal" #[] #[]
#guard !batch trapped (parents trapped) 0 "goal" #[("loop",0)] #[("loop",0)]
