import Steam.CatalogReduction

open Steam

private def fixture := r#"{"build":1,"entries":{"start":"a+1"},"nodes":{
  "a+1":{"options":["b+2","b+2"],"score":[0,2]},
  "b+2":{"options":["gate","end+20"]},
  "gate":{"test":["and",["visited","a+1"],["picked","a+1",1],["score",2],
    ["clear",17]],"yes":"end+21","no":"end+20"},
  "end+20":{"marker":null},"end+21":{"marker":3}}}"#

private def rows : Reduction.Rows :=
  #[⟨"a+1", #[1,2]⟩, ⟨"b+2", #[3,3]⟩, ⟨"b+2", #[4,3]⟩, ⟨"end+20", #[]⟩, ⟨"end+21", #[]⟩]

private def matchesAll (json : String) (g : Reduction.Rows := rows) (clear : Int := 1) :=
  (do
    let c ← Catalog.decode (← Lean.Json.parse json) 1
    return c.checkReduction g "start" 0 (c.initial fun _ => clear) : Except String Bool).toOption == some true

#guard matchesAll fixture
#guard !matchesAll fixture rows 0
#guard !matchesAll (fixture.replace "[0,2]" "[0,1]")
#guard !matchesAll (fixture.replace "a+1\",1" "a+1\",0")
#guard !matchesAll (fixture.replace "\"start\":\"a+1" "\"start\":\"b+2")
#guard !matchesAll fixture (rows.set! 2 ⟨"b+2", #[3,3]⟩)
#guard !matchesAll fixture (rows.set! 2 ⟨"b+2", #[4]⟩)
#guard !matchesAll fixture (rows.set! 4 ⟨"end+21", #[0]⟩)

private def acceptsInputs (json : String) :=
  (do
    let c ← Catalog.decode (← Lean.Json.parse json) 1
    let bundle ← Lean.Json.parse r#"{"roots":{"start/0":0},"rows":[]}"#
    let _ ← c.reductionInputs bundle [("start",0)] [17]
    pure () : Except String Unit).isOk

#guard acceptsInputs fixture
#guard !acceptsInputs (fixture.replace "17" "18")
#guard !acceptsInputs (fixture.replace "\"start\":" "\"other\":\"b+2\",\"start\":")
