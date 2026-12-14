import Steam.Diagram

open Steam Lean

private def graph := r#"{"build":1,"entries":{"chapter":"a","extra":"end"},"nodes":{
  "a":{"options":["b","c"]},
  "b":{"test":["picked","a",0],"yes":"c","no":"end"},
  "c":{"options":["d","d"]},
  "d":{"options":["end","other"]},
  "end":{"marker":null},"other":{"marker":2}}}"#

private def chart := r#"{"build":1,"groups":{
  "a":{"a":["b","join/c"],"b":["join/c","join/end"]},
  "c":{"c":["join/d","join/d"],"d":["join/end","other"]}},
  "hidden":{"join/c":"c","join/d":"d","join/end":"end"}}"#

private def accepts (data : String) (source := graph) :=
  (do
    let c ← Catalog.decode (← Json.parse source) 1
    Diagram.verify c 1 (← Json.parse data) : Except String Unit).isOk

#guard accepts chart
#guard !accepts (chart.replace "\"build\":1" "\"build\":2")

-- Preserve choice indices and gate polarity even if both destinations exist.
#guard !accepts (chart.replace "[\"b\",\"join/c\"]" "[\"join/c\",\"b\"]")
#guard !accepts (chart.replace "[\"join/c\",\"join/end\"]" "[\"join/end\",\"join/c\"]")
#guard !accepts (chart.replace "[\"join/d\",\"join/d\"]" "[\"join/d\"]")

-- The same ordered edges still fail if a chapter or cross-group edge lands inside a group.
#guard !accepts (chart.replace "\"c\":{\"c\"" "\"d\":{\"c\"")
#guard !accepts chart (graph.replace "\"extra\":\"end\"" "\"extra\":\"d\"")
#guard !accepts (chart.replace "\"a\":{\"a\"" "\"b\":{\"a\"")
#guard !accepts (chart.replace "\"c\":{\"c\"" "\"x\":{\"c\"")
#guard !accepts (chart.replace "],\"b\":[" "]},\"b\":{\"b\":[")
#guard !accepts (chart.replace ",\"b\":[\"join/c\",\"join/end\"]" "")
#guard !accepts (chart.replace "\"c\":{\"c\":[" "\"c\":{\"b\":[\"join/c\",\"join/end\"],\"c\":[")
#guard !accepts (chart.replace "\"b\":[" "\"end\":[],\"b\":[")
#guard !accepts (chart.replace "\"b\":[" "\"unknown\":[],\"b\":[")

-- Joins must be complete, canonical, unambiguous and shared by every incoming option.
#guard !accepts (chart.replace "\"join/c\":\"c\"" "\"join/c\":\"d\"")
#guard !accepts (chart.replace "join/c" "join/wrong")
#guard !accepts (chart.replace "\"join/c\":\"c\"," "")
#guard !accepts (chart.replace "\"join/c\":\"c\"" "\"join/c\":\"join/d\"")
#guard !accepts (chart.replace "\"hidden\":{" "\"hidden\":{\"join/other\":\"other\",")
#guard !accepts (chart.replace "\"hidden\":{" "\"hidden\":{\"b\":\"b\",")
#guard !accepts (chart.replace "\"join/d\",\"join/d\"" "\"d\",\"join/d\"")

-- A real terminal cannot be shadowed by the otherwise correct name of a join.
#guard !accepts (chart.replace "\"other\"" "\"join/c\"") (graph.replace "\"other\"" "\"join/c\"")

-- A menu-free chapter needs no synthetic group.
#guard accepts r#"{"build":1,"groups":{},"hidden":{}}"#
  r#"{"build":1,"entries":{"extra":"end"},"nodes":{"end":{"marker":null}}}"#
