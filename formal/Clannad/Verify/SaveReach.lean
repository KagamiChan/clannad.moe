import Clannad.Verify.PlannerHot

namespace Clannad.Verify.Planner.Save.Reach

/- Reduced ordered decision diagrams for the preimage of a target. Terminals
0 and 1 denote empty and universal sets. A history variable has a distinct
absent value at index zero, even for menus with only one recorded answer. -/
private abbrev Branch := String × Array Nat

structure Diagram where
  unset : Std.HashMap (String × String) (Array String) := {}
  table : Array Branch := #[default, default]
  unique : Std.HashMap Branch Nat := {}
  cache : Std.HashMap (Nat × Nat × Nat) Nat := {}
  subs : Std.HashMap (Nat × String × Nat) Nat := {}
  deriving Inhabited

/-- An answer can be absent on one incoming edge of a join even if
another edge can carry it. Only current-run writes are eliminated. -/
def setup (idx : TargetIndex) : Diagram := Id.run do
  let mut unset : Std.HashMap (String × String) (Array String) := {}
  for (dst,parents) in idx.rev do
    if parents.size < 2 || !idx.fromRoot.contains dst then continue
    for (src,_) in parents do
      let mut keys := #[]
      for (k,desc) in idx.keyDesc do
        if desc.contains dst && !desc.contains src then keys := keys.push k
      unless keys.isEmpty do unset := unset.insert (src,dst) keys
  return {unset}

abbrev M := StateM Diagram

private def branch (k : String) (xs : Array Nat) : M Nat := do
  if xs.all (· == xs[0]!) then return xs[0]!
  let b := (k,xs)
  if let some i := (← get).unique[b]? then return i
  let i := (← get).table.size
  modify fun d => {d with table := d.table.push b, unique := d.unique.insert b i}
  return i

/-- Boolean conjunction, disjunction or exclusive disjunction. -/
private partial def combine (op : Nat) (x y : Nat) : M Nat := do
  let a := min x y
  let b := max x y
  if a == b then return if op == 2 then 0 else a
  if a == 0 then return if op == 0 then 0 else b
  if a == 1 && op != 2 then return if op == 0 then b else 1
  let key := (op,a,b)
  if let some i := (← get).cache[key]? then return i
  let (u,xs) := (← get).table[a]!
  let (v,ys) := (← get).table[b]!
  let k := if a == 1 || v < u then v else u
  let mut cs := #[]
  for i in [:if k == u then xs.size else ys.size] do
    cs := cs.push (← combine op (if u == k then xs[i]! else a) (if v == k then ys[i]! else b))
  let r ← branch k cs
  modify fun d => {d with cache := d.cache.insert key r}
  return r

def both := combine 0
def either := combine 1
def diff := combine 2

private partial def assign (x : Nat) (k : String) (i : Nat) : M Nat := do
  if x < 2 then return x
  let (u,xs) := (← get).table[x]!
  if u > k then return x
  if u == k then return xs[i]!
  let key := (x,k,i)
  if let some r := (← get).subs[key]? then return r
  let r ← branch u (← xs.mapM fun y => assign y k i)
  modify fun d => {d with subs := d.subs.insert key r}
  return r

abbrev Domains := Std.HashMap String (Array String)

private def clearKey (f : Nat) := "@clear" ++ toString f

def picked (dom : Domains) (k v : String) : M Nat :=
  branch k (#[0] ++ dom[k]!.map fun a => if a == v then 1 else 0)

def guards (dom : Domains) (gs : Array Gate) : M Nat := do
  let mut r := 1
  for g in gs do
    let b ← match g.kind with
      | "history" =>
        let k := g.key.getD ""
        branch k ((#[none] ++ (dom[k]?.getD #[]).map some).map fun v =>
          if (g.accepts.getD #[]).contains v then 1 else 0)
      | "clear" => branch (clearKey (g.flag.getD 0)) (if g.matches == some true then #[0,1] else #[1,0])
      | _ => branch "@0" ((Array.range 14).map fun (n : Nat) =>
          if permits {regs := Store.write [] ⟨.g,0⟩ n} g then 1 else 0)
    r ← both r b
  return r

private def pre (dom : Domains) (n : Node) (goal : Nat) : M Nat := do
  let mut r := goal
  if let some a := n.award then
    let k := clearKey a.flag
    r ← assign r k 1
    let fresh ← branch "@0" (← (Array.range 14).mapM fun (i : Nat) =>
      assign r "@0" (min 13 (Int.toNat (i + a.orbs))))
    r ← either (← both fresh (← branch k #[1,0])) (← both r (← branch k #[0,1]))
  if n.seen == some true then r ← assign r n.id (dom[n.id]!.toList.indexOf n.id + 1)
  if let some (k,v) := n.pick then r ← assign r k (dom[k]!.toList.indexOf v + 1)
  both r (← guards dom (n.gates.getD #[]))

/-- Least fixed point over resolved edges. Stop before revisiting the
checkpoint so a different answer on retry cannot justify this arm. -/
def backward (idx : TargetIndex) (dom : Domains) (target : String) (goal : Nat)
    (stop : Option String := none) : M (Std.HashMap String Nat) :=
  fun d => Id.run do
    -- Visit successors first to avoid propagating partial unions along
    -- every path of a diamond. Requeue only on a change around a cycle.
    let mut stack := [(target,false)]
    let mut seen : Std.HashSet String := {}
    let mut order := #[]
    while !stack.isEmpty do
      let (id,done_) := stack.head!
      stack := stack.tail!
      if done_ then
        order := order.push id
      else if some id != stop && !seen.contains id then
        seen := seen.insert id
        stack := (id,true) :: stack
        for (src,_) in idx.rev[id]?.getD #[] do stack := (src,false) :: stack
    let mut d := d
    let mut wins : Std.HashMap String Nat := {}
    let mut todo := order.reverse
    let mut i := 0
    while i < todo.size do
      let id := todo[i]!
      i := i+1
      seen := seen.erase id
      let some n := idx.nodes[id]? | continue
      let solve : M Nat := do
        let mut req := 0
        if id == target then req := goal
        else
          for e in n.edges do
            if e.unresolved == some true then continue
            let some r := wins[e.to]? | continue
            let mut via ← both r (← guards dom (e.gates.getD #[]))
            for k in (← get).unset[(id,e.to)]?.getD #[] do
              via ← assign via k 0
            req ← either req via
        pre dom n req
      let (next,d') := solve d
      d := d'
      if next == wins[id]?.getD 0 then continue
      wins := wins.insert id next
      for (src,_) in idx.rev[id]?.getD #[] do
        unless seen.contains src || some src == stop || src == target do
          seen := seen.insert src
          todo := todo.push src
    return (wins,d)

/-- At entry no current-run answers exist. Retain transferred variables
when checking AFTER STORY against the certified school archive. For a
counterexample independent of initial progress, quantify over every store. -/
partial def initial (x : Nat) (flags : Array Nat) (orbs : Nat)
    (school : Array String := #[]) (anyProgress := false) : M Bool := do
  if x < 2 then return x == 1
  let (k,xs) := (← get).table[x]!
  if school.contains k || (anyProgress && k.startsWith "@") then
    for y in xs do
      if ← initial y flags orbs school anyProgress then return true
    return false
  let i := if k == "@0" then orbs else if flags.any (clearKey · == k) then 1 else 0
  initial xs[i]! flags orbs school anyProgress

private def shadowSuffix := "\x01"

/-- Constrain history key `k` to equal its interleaved shadow variable `k ++ "\x01"`
across every value in `k`'s domain (including absence at index 0). Keeping each
shadow immediately adjacent to `k` avoids exponential BDD blowup across keys. -/
def shadowEq (dom : Domains) (k : String) : M Nat := do
  let n := (dom[k]?.getD #[]).size + 1
  let mut r := 0
  for i in [:n] do
    let mask := (Array.mkArray n 0).set! i 1
    let eq ← both (← branch k mask) (← branch (k ++ shadowSuffix) mask)
    r ← either r eq
  return r

private partial def projectShadowGo (x : Nat) : StateT (Std.HashMap Nat Nat) M Nat := do
  if x < 2 then return x
  if let some r := (← get)[x]? then return r
  let (k,xs) := (← (get : M Diagram)).table[x]!
  let r ←
    if k.endsWith shadowSuffix then
      let cs ← xs.mapM projectShadowGo
      liftM (branch (k.dropRight shadowSuffix.length) cs)
    else if k.startsWith "@" then
      let mut acc := 0
      for y in xs do
        let py ← projectShadowGo y
        acc ← liftM (either acc py)
      pure acc
    else
      projectShadowGo xs[0]!
  modify fun m => m.insert x r
  return r

/-- Project a root BDD onto the transferred school shadow variables: fix
current-run history keys to absent (index 0), existentially quantify persistent
progress (`"@0"` and `"@clear*"`), and rename each shadow variable back to `k`. -/
def projectShadow (x : Nat) : M Nat :=
  (projectShadowGo x).run' {}

end Clannad.Verify.Planner.Save.Reach
