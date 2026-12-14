import Steam.Opportunities

open Steam Lean

-- The first answer loses A only in the second history. The second answer
-- loses B in both. A history without either route creates no new loss.
private def rows : Reduction.Rows := #[
  ⟨"menu",#[3,4]⟩, ⟨"menu",#[5,6]⟩, ⟨"menu",#[7,7]⟩,
  ⟨"later",#[4,5]⟩, ⟨"a1",#[]⟩, ⟨"b",#[]⟩, ⟨"a2",#[]⟩, ⟨"common",#[]⟩]

private def graph := r#"{"nodes":{"a1":{"marker":null,"section":"A"},
  "a2":{"marker":1,"section":"A"},"b":{"marker":2,"section":"B"},
  "common":{"marker":null,"section":"shared"}}}"#

private def advice := r#"{"menu":[{"lose":[],"risk":["A"]},{"lose":["B"],"risk":[]}],
  "later":[{"lose":["B"],"risk":[]},{"lose":["A"],"risk":[]}]}"#

private def accepts (data : String) (states := rows) (source := graph) :=
  (do
    let events ← Json.parse r#"{"routes":["B","A"]}"#
    Opportunities.verify states events (← Json.parse source) (← Json.parse data) : Except String Unit).isOk

#guard accepts advice
#guard !accepts (advice.replace "\"lose\":[],\"risk\":[\"A\"]" "\"lose\":[\"A\"],\"risk\":[]")
#guard !accepts (advice.replace "\"lose\":[\"B\"],\"risk\":[]" "\"lose\":[],\"risk\":[\"B\"]")
#guard !accepts (advice.replace "\"later\"" "\"unknown\"")
#guard !accepts "{}"

-- Losing the shared continuation closes both routes. Selecting it preserves
-- both, so the unaffected answer must be present as a pair of empty arrays.
private def fork : Reduction.Rows :=
  #[⟨"start",#[3,1]⟩, ⟨"later",#[2,4]⟩, ⟨"a1",#[]⟩, ⟨"common",#[]⟩, ⟨"b",#[]⟩,
    ⟨"indifferent",#[3,3]⟩]
private def sorted := r#"{"start":[{"lose":["A","B"],"risk":[]},{"lose":[],"risk":[]}],
  "later":[{"lose":["B"],"risk":[]},{"lose":["A"],"risk":[]}]}"#

#guard accepts sorted fork
#guard !accepts (sorted.replace "[\"A\",\"B\"]" "[\"B\",\"A\"]") fork
#guard !accepts (sorted.replace ",{\"lose\":[],\"risk\":[]}" "") fork
#guard !accepts (sorted.replace "\"start\":" "\"indifferent\":[],\"start\":") fork
#guard !accepts sorted fork (graph.replace "\"marker\":null," "")

-- A forged distance cannot omit a reachable parent, mark a different
-- terminal as reachable, or justify a positive label by cycling.
private def single : Reduction.Rows := #[⟨"m",#[1,2]⟩, ⟨"a1",#[]⟩, ⟨"b",#[]⟩]
#guard Opportunities.certified single (· == "a1") (fun i => #[2,1,0][i]!)
#guard !Opportunities.certified single (· == "a1") (fun i => #[0,1,0][i]!)
#guard !Opportunities.certified single (· == "a1") (fun i => #[2,1,1][i]!)
#guard !Opportunities.certified #[⟨"m",#[0]⟩] (· == "a1") (fun _ => 1)

private def rootsOK (states : Reduction.Rows) (starts : String) :=
  (do
    Opportunities.verifyRoots states (← Json.parse starts) : Except String Unit).isOk

#guard rootsOK single r#"{"chapter/0":0}"#
#guard !rootsOK (single.push ⟨"m",#[1,1]⟩) r#"{"chapter/0":0}"#
#guard !rootsOK single r#"{"chapter/0":0,"chapter/1":4}"#
#guard !rootsOK (single.set! 0 ⟨"m",#[1,2,3]⟩) r#"{"chapter/0":0}"#
#guard !rootsOK fork r#"{"chapter/0":0}"#
#guard rootsOK fork r#"{"chapter/0":0,"chapter/1":5}"#
