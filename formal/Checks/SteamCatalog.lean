import Steam.Catalog

open Steam

private def direct := r#"{"build":1,"entries":{"start":"end+20"},
  "nodes":{"end+20":{"marker":null}}}"#

private def accepts (graph : String) (answers : List Answer) (pc : Nat)
    (prior : List Answer := []) (regs : Nat → Int := fun _ => 0) : Bool :=
  (do
    let c ← Catalog.decode (← Lean.Json.parse graph) 1
    c.check "start" regs prior answers ⟨"end", pc⟩ : Except String Unit).toOption.isSome

#guard accepts direct [] 20
#guard !accepts direct [] 21
#guard !accepts direct [⟨⟨"end", 20⟩, 0⟩] 20
#guard !accepts (direct.replace "1" "2") [] 20

private def graph := r#"{"build":1,"entries":{"start":"a+1","later":"b+2"},"nodes":{
  "a+1":{"options":["b+2","b+2"],"score":[0,2]},
  "b+2":{"options":["gate","end+20"]},
  "gate":{"test":["and",["visited","a+1"],["picked","a+1",1],["score",2],
    ["or",["clear",17],["not",["picked","b+2",0]]]],"yes":"end+21","no":"end+20"},
  "end+20":{"marker":null},"end+21":{"marker":3}}}"#

private def first : Answer := ⟨⟨"a", 1⟩, 1⟩
private def second : Answer := ⟨⟨"b", 2⟩, 0⟩
private def cleared (n : Nat) : Int := if n == 17 then 1 else 0

#guard accepts graph [first, second] 21 [] cleared
#guard accepts graph [first, second] 20
#guard !accepts graph [first, second] 21
#guard !accepts graph [first] 21 [] cleared
#guard !accepts graph [first, {second with index := 2}] 21 [] cleared
#guard !accepts (graph.replace "[0,2]" "[0,1]") [first, second] 21 [] cleared
#guard !accepts (graph.replace "a+1\",1" "a+1\",0") [first, second] 21 [] cleared
#guard !accepts (graph.replace "b+2\",\"b+2" "b+2\",\"end+21") [first, second] 21 [] cleared

private def later (prior : List Answer) (pc : Nat) : Bool :=
  (do
    let c ← Catalog.decode (← Lean.Json.parse graph) 1
    c.check "later" cleared prior [second] ⟨"end", pc⟩ : Except String Unit).toOption.isSome

#guard later [first] 21
#guard later [] 20
#guard !later [] 21
#guard !later [{first with index := 0}] 21

-- A valid path must not hide a broken alternative.
#guard !accepts (graph.replace "\"gate\",\"end+20\"" "\"gate\",\"b+2\"") [first, second] 21 [] cleared
#guard !accepts (graph.replace "\"gate\",\"end+20\"" "\"gate\",\"absent\"") [first, second] 21 [] cleared
#guard !accepts (graph.replace "\"nodes\":{" "\"nodes\":{\"orphan\":{\"marker\":null},") [first, second] 21 [] cleared

private def arms (answers : List Answer) :=
  (do
    let c ← Catalog.decode (← Lean.Json.parse graph) 1
    c.walk "start" cleared [] answers ⟨"end", 21⟩ : Except String (List (String × Bool))).toOption

#guard arms [first,second] == some [("gate",true)]
