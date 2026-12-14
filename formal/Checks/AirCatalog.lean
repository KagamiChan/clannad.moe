import Air.Catalog

open Lean Steam

private def graph := r#"{"build":1,"entries":{"seen170":"seen190+183028",
 "seen700":"summer+0","seen800":"extra+0","seen163":"bird+1"},
 "nodes":{"seen190+183028":{"options":["seen241+415282","seen241+415282"]},
 "seen241+415282":{"marker":1},"summer+0":{"marker":2},"extra+0":{"marker":3},
 "bird+1":{"options":["gate","early+0"]},
 "gate":{"test":["picked","seen190+183028",0],"yes":"detour+0","no":"direct+0"},
 "detour+0":{"marker":4},"direct+0":{"marker":5},"early+0":{"marker":null}}}"#

private def bundle := r#"{"listened":[9],"roots":{"seen170/0":0,"seen700/0":2,"seen800/0":3,
 "seen163/0":4,"seen163/1":5},"rows":[
 {"site":"seen190+183028","children":[9,1]},{"site":"seen241+415282","children":[]},
 {"site":"summer+0","children":[]},{"site":"extra+0","children":[]},
 {"site":"bird+1","children":[6,8]},{"site":"bird+1","children":[7,8]},
 {"site":"direct+0","children":[]},{"site":"detour+0","children":[]},
 {"site":"early+0","children":[]},{"site":"seen241+415282","children":[]}]}"#

private def accepts (g b : String) :=
  (do
    let c ← Catalog.decode (← Json.parse g) 1
    Air.verifyCatalog c (← Json.parse b) : Except String Unit).isOk

#guard accepts graph bundle
#guard !accepts graph (bundle.replace "seen163/0\":4" "seen163/0\":5")
#guard !accepts graph (bundle.replace "seen163/1\":5" "seen163/1\":4")
#guard !accepts (graph.replace "183028\",0" "183028\",1") bundle
#guard !accepts (graph.replace "seen700\":\"summer" "seen700\":\"extra") bundle

#guard !accepts graph (bundle.replace "[9,1]" "[1,9]")
#guard !accepts graph (bundle.replace "[9]" "[]")

-- The bird chapter has no point counter.
#guard !accepts (graph.replace "\"bird+1\":{\"options\"" "\"bird+1\":{\"score\":[1,0],\"options\"") bundle

private def birdPlan := r#"{"seen163/0":{},"seen163/1":{"detour":{
  "dreamWitness":[["seen190+183028",0]],"requires":[["seen190+183028",0]],
  "exclude":["seen190+183028",1],"witness":[["bird+1",0]],"exit":"detour+0"}}}"#

private def checkPlanFile (file : String) :=
  (do
    let c ← Catalog.decode (← Json.parse graph) 1
    let event : Event := ⟨("bird+1",0), [("seen190+183028",0)], some ("seen190+183028",1), "guard", none⟩
    let plans ← eventRoutes [("seen163",0),("seen163",1)] #[("detour",event)]
      (← Air.eventRoute c) (← Json.parse file)
    let route : EventRoute := ⟨"detour", "seen170", 0, [("seen190+183028",0),("bird+1",0)], "detour+0"⟩
    return plans == [("seen163/1",route)] : Except String Bool).toOption == some true

#guard checkPlanFile birdPlan
#guard !checkPlanFile (birdPlan.replace "requires" "unused")
#guard !checkPlanFile (birdPlan.replace "exclude" "unused")
#guard !checkPlanFile (birdPlan.replace "seen163/0" "seen163/X" |>.replace "seen163/1" "seen163/0"
  |>.replace "seen163/X" "seen163/1")
#guard !checkPlanFile (birdPlan.replace "bird+1" "seen190+183028")
#guard !checkPlanFile (birdPlan.replace "detour+0" "direct+0")

private def inventory (plans : String) :=
  (do
    let c ← Catalog.decode (← Json.parse graph) 1
    let data ← Json.parse bundle
    let rows ← fromJson? (← data.getObjVal? "rows")
    let roots ← data.getObjVal? "roots"
    let event : Event := ⟨("bird+1",0), [("seen190+183028",0)], none, "guard", none⟩
    let eligible ← Air.eventEligibility c rows roots data
    verifyEventInventory [("seen163",0),("seen163",1)] #[("detour",event)] roots
      (← Json.parse plans) eligible : Except String Unit).isOk

#guard inventory birdPlan
#guard !inventory (birdPlan.replace "\"detour\":" "\"other\":")
#guard !inventory (birdPlan.replace "\"seen163/0\":{}" "\"seen163/0\":{\"detour\":{}}")

private def fromDream : List Required.Pick := [("seen190+183028",0),("seen163+9072",1)]
#guard Air.goalPicks "seen163/1" "seen170" 0 fromDream == some [("seen163+9072",1)]
#guard Air.goalPicks "seen163/0" "seen170" 0 fromDream == none
#guard Air.goalPicks "seen163/1" "seen170" 0 [("seen190+183028",0)] == none
#guard Air.goalPicks "seen163/1" "seen700" 0 fromDream == none
#guard Air.goalPicks "seen700/0" "seen700" 0 [] == some []
