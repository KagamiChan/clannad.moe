import Air.Reduction
import Steam.Catalog
import Steam.Replay
import Air.Evidence

namespace Air
open Steam

def entries : List (String × Nat) :=
  [("seen170",0),("seen700",0),("seen800",0),("seen163",0),("seen163",1)]

def chapterPost (p : Compiled) (bundle : Lean.Json) (allowed : Reduction.Post) (missing : Std.HashSet String) :
    Except String (Reduction.Rows → Reduction.Post) := do
  let some entry := p.scenes.findIdx? (· == "seen163") | throw "Missing bird chapter"
  let roots ← bundle.getObjVal? "roots"
  let off ← (← roots.getObjVal? "seen163/0").getNat?
  let on ← (← roots.getObjVal? "seen163/1").getNat?
  let heard ← Lean.fromJson? (← bundle.getObjVal? "listened")
  return fun rows =>
    let safe := Guard.protect missing (Reduction.atExit rows allowed completion)
    Guard.protect missing (chain p rows safe entry off on heard)

def validate (p : Compiled) (missing : Std.HashSet String) (post : Reduction.Rows → Reduction.Post) (rows : Reduction.Rows) (scene : String) (entry root h : Nat) :=
  if scene == "seen163" then bird p missing rows entry root h
  else Reduction.check p rows entry root [] (post rows)

/-- The bird chapter is conditional on admission. Only DREAM save slots cross the boundary. -/
def verifyPath (model : Compiled) (catalog : Catalog) (entry : String) (history : Nat)
    (answers : List Answer) (target : Loc) : Option Trace := do
  unless history == 0 && ["seen170", "seen700", "seen800"].contains entry do none
  let (first, bird) := answers.span (fun a => a.menu.scene != "seen163")
  let firstExit := if bird.isEmpty then target else Loc.mk "seen241" 415282
  let firstGates ← (catalog.walk entry (fun _ => 0) [] first firstExit).toOption
  let saved ← run model entry [] first firstExit
  if bird.isEmpty then return {saved with gates := firstGates}
  unless entry == "seen170" do none
  let projected := Carry.project (fun k => saved.regs.read (slot k))
  let regs := (List.range 69).map fun i => (slot (12001 + i), projected (12001 + i))
  let birdGates ← (catalog.walk "seen163" projected first bird target).toOption
  let final ← run model "seen163" regs bird target
  return {final with arms := saved.arms ++ final.arms, gates := firstGates ++ birdGates,
                     beforeMenus := saved.beforeMenus ++ final.beforeMenus}

end Air
