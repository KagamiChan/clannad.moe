import Clannad.SkipBypass

namespace Clannad.Verify.SkipCauseSufficiency
open SkipBypass

/-- The web projection may filter and deduplicate bypasses, but flattens
the remaining chains. Keep the root menu fixed. A skipped reference is
a dependency for coverage, not itself a positive bypass observation. -/
inductive Watch where
  | dependency (id : String)
  | bypass (id : String)

def Watch.id : Watch → String
  | .dependency id | .bypass id => id

def rows (cs : Guide.SkipCauses) : Nat → String → List Watch
  | 0, _ => []
  | n+1, id =>
    match cs.causes[id]? with
    | none => []
    | some cause =>
      if cause.explicitBypasses.isNone then cause.entrances.toList.map (.dependency ·.ref.nodeId)
      else cause.bypasses.toList.flatMap fun b =>
        .bypass b.nodeId :: b.skipped.toList.flatMap fun prev => .dependency prev :: rows cs n prev

/-- Precision for the scoped answer cited by a physical entrance.
These registers refine the backward slice. Unknown tests still fork. -/
private def entranceKeys : Cursor → List Nat
  | ⟨417,345⟩ => [204]
  | ⟨3423,110⟩ => [1089,320]
  | ⟨6424,20⟩ | ⟨6426,679⟩ => [9,11]
  | ⟨6424,249⟩ => [9,11,320]
  | ⟨1428,1092⟩ => [111,112]
  | _ => []

def spec (p : Program) (c : Catalog) (cs : Guide.SkipCauses)
    (menu : String) (nodes : Array Guide.Node) (only saved : Bool) : Option Spec := do
  let path := if only then [] else rows cs (cs.causes.size+1) menu
  let ids := (menu :: path.map Watch.id).eraseDups
  guard (ids.all fun id => !(sitesFor c id).isEmpty)
  let watch := ids.flatMap fun id => (sitesFor c id).toList
  let targets := (if saved then saves p else []) ++
    nodes.toList.flatMap fun n => (sitesFor c n.id).toList.map (·.site)
  let priorKeys := (watch.flatMap fun z =>
    z.prior.toList.flatMap fun os => os.toList.flatMap keysFor).eraseDups
  let keys := ((sitesFor c menu).toList.flatMap (fun z =>
    extra z.site.cursor ++ if only then [] else entranceKeys z.site.cursor) ++
    priorKeys ++ watch.flatMap (fun z => keysFor z.site) ++
    (if only then targets.flatMap keysFor else [])).eraseDups
  let blocked := path.filterMap fun
    | .bypass id => some id
    | .dependency _ => none
  let entrances := if only then [] else cs.causes[menu]?.toList.flatMap fun ca =>
    if ca.explicitBypasses.isNone then ca.entrances.toList.map (·.ref.nodeId) else []
  return {menu,priorKeys,causes := cs,watch,targets,keys,only,blocked,entrances}

def certify (p : Program) (g : Solver.Graph) (c : Catalog) (cs : Guide.SkipCauses)
    (menu : String) (nodes : Array Guide.Node) (only saved : Bool) :=
  (spec p c cs menu nodes only saved).any fun q =>
    nodes.all (fun n => !(sitesFor c n.id).isEmpty) &&
    (!saved || (!(saves p).isEmpty && covers p q)) && !q.targets.isEmpty && check p g q

variable {p : Program} {g : Solver.Graph} {q : Spec} {s : State} {xs : MenuVisits} {ids : List String}

/-- On every prefix from a VM entry up to title, even a flattened upstream
row alone excludes the source menu, without assuming the intervening rows,
a rejoin, or the later condition. -/
theorem bypass_sound (vm : layout p g) (ok : check p g q) (play : Play p q s xs ids)
    {row : String} (member : row ∈ q.blocked) (taken : row ∈ ids) : q.menu ∉ ids := by
  have sep := (check_sound vm ok play).1
  simp [separate] at sep
  exact sep.resolve_right fun h => h.1 row member taken

/-- At the end of any such prefix, missing the sole entrance, or missing
*all* alternatives together, excludes a visit in that prefix. This says
nothing about a future choice after an unfinished prefix. -/
theorem excluded_sound (vm : layout p g) (ok : check p g q) (play : Play p q s xs ids)
    (nonempty : q.entrances ≠ []) (miss : ∀ e ∈ q.entrances, e ∉ ids) : q.menu ∉ ids := by
  have sep := (check_sound vm ok play).1
  simp [separate,nonempty] at sep
  exact sep.resolve_right fun ⟨_,e,mem,hit⟩ => miss e mem hit

end Clannad.Verify.SkipCauseSufficiency
