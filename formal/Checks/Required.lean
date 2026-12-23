import Steam.Goals

open Steam.Required

-- A shortcut to the goal invalidates the alleged requirement.
private def fork : Array Row := #[⟨"menu", #[1, 2]⟩, ⟨"goal", #[]⟩, ⟨"other", #[]⟩]
#guard check fork 0 "goal" ("menu", 0)
#guard !check fork 0 "goal" ("menu", 1)
#guard !check (fork.set! 2 ⟨"other", #[1]⟩) 0 "goal" ("menu", 0)
#guard !check fork 0 "unreachable" ("menu", 0)
#guard disconnects fork 0 "goal" ("menu", 0)
#guard !disconnects fork 0 "goal" ("menu", 1)
#guard !disconnects (fork.set! 2 ⟨"other", #[1]⟩) 0 "goal" ("menu", 0)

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
#guard Steam.checkPlan detour 0 "goal" route #[("join",0)]
#guard !Steam.checkPlan detour 0 "goal" route #[]
#guard !Steam.checkPlan detour 0 "goal" route #[("left",0), ("join",0)]
#guard !Steam.checkPlan detour 0 "goal" route #[("join",0), ("join",0)]
#guard !Steam.checkPlan detour 0 "other" route #[("join",1)]
#guard Steam.checkTargets detour 0 ["goal", "other"]
#guard !Steam.checkTargets detour 0 ["goal"]

-- A valid alternative can retain all mandatory answers and still be longer.
private def shorter := detour.set! 0 ⟨"start", #[1,3]⟩
#guard Steam.checkPlan shorter 0 "goal" #[("start",1),("join",0)] #[("join",0)]
#guard !Steam.checkPlan shorter 0 "goal" route #[("join",0)]
#guard Steam.checkPlan detour 0 "goal" #[("start",1),("right",0),("join",0)] #[("join",0)]
#guard Steam.checkPlan detour 4 "goal" #[] #[]

-- A second terminal row with the same site can supply the shorter path.
private def splitGoal : Array Row :=
  #[⟨"start", #[1,2]⟩, ⟨"middle", #[3]⟩, ⟨"goal", #[]⟩, ⟨"goal", #[]⟩]
#guard !Steam.checkPlan splitGoal 0 "goal" #[("start",0),("middle",0)] #[]
#guard Steam.checkPlan splitGoal 0 "goal" #[("start",1)] #[]
#guard !Steam.checkPlan splitGoal 0 "goal" #[] #[]
