import Steam.Reduction

open Steam
private def model := compile #[
  ⟨⟨"s", 10⟩, .menu 1 2, 20⟩,
  ⟨⟨"s", 20⟩, .branch 1 .eq 0 ⟨"s", 40⟩, 30⟩,
  ⟨⟨"s", 30⟩, .exit, 40⟩,
  ⟨⟨"s", 40⟩, .exit, 50⟩]

private def accepts (children : Array Nat) (root := 0) :=
  model.any fun p => Reduction.check p
    #[⟨"s+10", children⟩, ⟨"s+30", #[]⟩, ⟨"s+40", #[]⟩] 0 root []

#guard accepts #[1,2]
#guard !accepts #[1]
#guard !accepts #[2,1]
#guard !accepts #[1,1]
#guard !accepts #[1,2] 1

-- Both arms and the only menu must be allowed, even on an unchosen path.
private def covered (missing : String) :=
  model.any fun p => Reduction.check p
    #[⟨"s+10", #[1,2]⟩, ⟨"s+30", #[]⟩, ⟨"s+40", #[]⟩] 0 0 []
    (fun _ id => .lit (id != missing))

#guard covered "s+99"
#guard !covered "s+20:False"
#guard !covered "s+20:True"
#guard !covered "s+10"

-- The same continuation either returns through a helper or recurses
-- without a base case. A pending rank must never justify the latter.
private def returnsThrough (target : String) :=
  (compile #[
    ⟨⟨"s", 10⟩, .call ⟨target, 10⟩, 20⟩,
    ⟨⟨"s", 20⟩, .exit, 30⟩,
    ⟨⟨"helper", 10⟩, .ret, 20⟩]).any fun p =>
      Reduction.check p #[⟨"s+20", #[]⟩] 0 0 []

#guard returnsThrough "helper"
#guard !returnsThrough "s"

-- Specializing the continuation must neither assume the menu guard nor
-- hide a contradictory obligation on the second answer.
private def guardedMenu (initial expected : Nat) :=
  model.any fun p => Reduction.check p
    #[⟨"s+10", #[1,2]⟩, ⟨"s+30", #[]⟩, ⟨"s+40", #[]⟩] 0 0 [(slot 2, initial)]
    (fun _ id => if id == "s+10" then Reduction.flag 2 7
      else if id == "s+40" then Reduction.flag 2 expected else .lit true)

#guard guardedMenu 7 7
#guard !guardedMenu 6 7
#guard !guardedMenu 7 8

-- Both the digest and the support bit collide. The two tests must still
-- refer to different registers when rewritten through the same cache.
private def collision : Bool := Id.run do
  let test := fun k => Reduction.Formula.fork 0 (some (.read (slot k))) (.lit true) (.lit false)
  let (a, cache) := (Reduction.Formula.rewrite (slot 1) (.lit 1) (test 1)).run {}
  let b := (Reduction.Formula.rewrite (slot 1) (.lit 1) (test 63)).run' cache
  return a.val.eval [] && !b.val.eval [] && b.val.eval [(slot 63,1)]

#guard collision

-- Projected zeros have to discharge the obligation even when no later
-- substitution touches the eliminated register.
#guard Reduction.Formula.project (fun _ => false) (Reduction.flag 9 0) == .lit true
