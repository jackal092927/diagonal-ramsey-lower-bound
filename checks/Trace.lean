import Round2
import Lean.Util.CollectAxioms

/-!
A supplementary dependency matrix. Each column follows one theorem's kernel
type and proof term transitively. Only declarations of project modules are
printed. All ancestors, including imports, participate in the dependency check.
-/
open Lean
set_option autoImplicit false
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let targets := #[
    `Round2.diagonal_ramsey_fixed, `Round2.diagonal_ramsey_family,
    `Round2.diagonal_ramsey_liminf, `Round2.equation_14,
    `Round2.diagonal_ramsey_graphs, `Round2.diagonal_ramsey_graphs_family,
    `Round2.decimal_lower, `Round2.Enclosure.xi_interval, `Round2.Enclosure.gain_interval]
  let mut columns : Array NameSet := #[]
  for n in targets do
    let some (.thmInfo _) := env.checked.get.find? n
      | throwError "Expected a theorem {n}"
    let (_, s) := ((Lean.CollectAxioms.collect n).run env).run {}
    for a in s.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Disallowed dependency {a} in {n}"
    let mut required := #[`Round2.root_unique, `Round2.xi_spec]
    if n != `Round2.Enclosure.xi_interval && n != `Round2.Enclosure.gain_interval then
      required := required ++ #[
        `Round2.R_least, `Round2.Tree.replace, `Round2.Tree.Selected.avoid,
        `Round2.Tree.inclusion_A, `Round2.Aux.inclusion_pool, `Round2.fixed_support,
        `Round2.Aux.Marking.sound, `Round2.exposure_7, `Round2.large_family,
        `Round2.cap_bound, `Round2.simultaneous, `Round2.Rule.ramsey,
        `Round2.Standard.regular_parent, `Round2.Standard.rare_eventually,
        `Round2.Packet.forest_pay, `Round2.Params.Frame.library_pay,
        `Round2.Edge.twin_bound, `Round2.Params.exceptional_ae,
        `Round2.Standard.exception_bound, `Round2.Standard.marked_estimate,
        `Round2.Standard.count_estimate, `Round2.Standard.estimate_D,
        `Round2.Standard.lower_of_cert, `Round2.intensity_limit]
      if n == `Round2.diagonal_ramsey_fixed || n == `Round2.diagonal_ramsey_graphs then
        required := required.push `Round2.cert_fixed
      else
        required := required.push `Round2.cert_exists
      if n == `Round2.diagonal_ramsey_liminf || n == `Round2.equation_14 then
        required := required.push `Round2.family_to_limit
      if n == `Round2.diagonal_ramsey_graphs || n == `Round2.diagonal_ramsey_graphs_family then
        required := required ++ #[`Round2.lower_iff_colorings, `Round2.floor_bridge]
      if n == `Round2.decimal_lower then
        required := required.push `Round2.Enclosure.xi_interval
    for a in required do
      unless s.visited.contains a do throwError "Missing proof dependency {a} in {n}"
    columns := columns.push s.visited
  -- The pinned kernel replay skips declarations classified as partial or non-kernel. Check every
  -- imported ancestor of the target theorems, then identify the only skipped
  -- project entries, three generated compiler helpers for recursive definitions.
  let helpers := #[`Round2.Params.path._unsafe_rec, `Round2.Params.sides._unsafe_rec,
    `Round2.iterate._unsafe_rec]
  let mut skipped := 0
  let mut decls : Array Name := #[]
  for (n, ci) in env.constants do
    if (ci.isUnsafe || ci.isPartial) && columns.any (fun s => s.contains n) then
      throwError "Final dependency outside the replay domain {n}"
    if let some i := env.getModuleIdxFor? n then
      if (`Round2).isPrefixOf env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then
          unless !ci.isUnsafe && ci.isPartial && helpers.contains n do
            throwError "Unexpected declaration outside the replay domain {n}"
          skipped := skipped + 1
        decls := decls.push n
  unless skipped == helpers.size do throwError "Unexpected replay inventory"
  if decls.isEmpty then throwError "No project constants found"
  IO.println (String.intercalate "\t" ("declaration" :: targets.toList.map toString))
  for n in decls.qsort (fun a b => a.toString < b.toString) do
    let row := columns.toList.map fun c => if c.contains n then "1" else "0"
    IO.println (String.intercalate "\t" (n.toString :: row))
