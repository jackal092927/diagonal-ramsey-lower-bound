module

import all Round2.Alternatives
import all Round2.Arithmetic
import all Round2.Attachment
import all Round2.Auxiliary
import all Round2.BranchCaps
import all Round2.BranchCover
import all Round2.BranchInputs
import all Round2.Budget
import all Round2.CandidateMass
import all Round2.Catalog
import all Round2.CatalogBounds
import all Round2.CatalogSum
import all Round2.CliqueAverage
import all Round2.CliqueLinks
import all Round2.Closure
import all Round2.ClusterGrowth
import all Round2.ClusterTail
import all Round2.Clusters
import all Round2.Connected
import all Round2.Counting
import all Round2.Cover
import all Round2.Crowding
import all Round2.Cut
import all Round2.Decay
import all Round2.Density
import all Round2.Descendants
import all Round2.Discount
import all Round2.Duo
import all Round2.Edges
import all Round2.Enclosure
import all Round2.Enumeration
import all Round2.Exceptions
import all Round2.Exposure
import all Round2.FeeScale
import all Round2.FeeSplit
import all Round2.Fees
import all Round2.Finite
import all Round2.ForestCover
import all Round2.FreeSubset
import all Round2.Fresh
import all Round2.Geometry
import all Round2.Graft
import all Round2.GraftCount
import all Round2.Graph
import all Round2.GroupSum
import all Round2.Groups
import all Round2.Growing
import all Round2.Growth
import all Round2.Headroom
import all Round2.Hits
import all Round2.Induction
import all Round2.Integration
import all Round2.Intrinsic
import all Round2.Law
import all Round2.LocalEstimate
import all Round2.ManyTail
import all Round2.Marginal
import all Round2.MarkedBound
import all Round2.MarkedEstimate
import all Round2.Masks
import all Round2.Mass
import all Round2.Minimum
import all Round2.Moment
import all Round2.MomentTail
import all Round2.NodeFactors
import all Round2.NodePrice
import all Round2.Normalization
import all Round2.NullCases
import all Round2.Numeric
import all Round2.Overhead
import all Round2.Overlap
import all Round2.Packet
import all Round2.PacketOps
import all Round2.PairMass
import all Round2.PairSum
import all Round2.PairTail
import all Round2.Parent
import all Round2.PathBound
import all Round2.PathCover
import all Round2.Patterns
import all Round2.Pieces
import all Round2.PolyLog
import all Round2.Positions
import all Round2.Probability
import all Round2.Product
import all Round2.Ramsey
import all Round2.Rank
import all Round2.Rare
import all Round2.Rates
import all Round2.Recolor
import all Round2.Record
import all Round2.Reduction
import all Round2.Repertoire
import all Round2.Replacement
import all Round2.Representatives
import all Round2.RootPrice
import all Round2.Routes
import all Round2.ScaleBounds
import all Round2.Selection
import all Round2.Separation
import all Round2.Series
import all Round2.ShapeSum
import all Round2.SideBound
import all Round2.Single
import all Round2.Stamps
import all Round2.StepPrice
import all Round2.StepSum
import all Round2.Stirling
import all Round2.Subtraction
import all Round2.Support
import all Round2.Tails
import all Round2.Target
import all Round2.TestSum
import all Round2.Tilt
import all Round2.TraceCases
import all Round2.TraceTests
import all Round2.Tree
import all Round2.TreeTerm
import all Round2.TwinBound
import all Round2.TwinGeometry
import all Round2.TwinScalar
import all Round2.Unroll
import all Round2.WalkSupport
import all Round2.WitnessSum
import all Round2.Witnesses
import Lean.Util.CollectAxioms

/-!
A supplementary dependency matrix. Each column follows one theorem's kernel
type and proof term transitively. Only declarations of project modules are
printed. The walk follows types and values through project declarations; a
declaration of another module (Lean core or Mathlib) contributes the axioms that Lean
recorded for it when that module was compiled. `import all` loads the private part of
every project module, so that proofs of imported project theorems are visible.
-/
open Lean
set_option autoImplicit false
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let isProject (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => (`Round2).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let targets := #[
    `Round2.diagonal_ramsey_fixed, `Round2.diagonal_ramsey_family,
    `Round2.diagonal_ramsey_liminf, `Round2.equation_14,
    `Round2.diagonal_ramsey_graphs, `Round2.diagonal_ramsey_graphs_family,
    `Round2.decimal_lower, `Round2.Enclosure.xi_interval, `Round2.Enclosure.gain_interval]
  let mut columns : Array NameSet := #[]
  for n in targets do
    let some (.thmInfo _) := env.checked.get.find? n
      | throwError "Expected a theorem {n}"
    let mut visited : NameSet := {}
    let mut axioms : NameSet := {}
    let mut stack : Array Name := #[n]
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      if visited.contains c then continue
      visited := visited.insert c
      unless isProject c do
        for a in (← collectAxioms c) do
          axioms := axioms.insert a
        continue
      match env.checked.get.find? c with
      | some (.axiomInfo _) => axioms := axioms.insert c
      | some (.defnInfo v) => stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.thmInfo v) => stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.opaqueInfo v) => stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
      | some (.quotInfo _) => pure ()
      | some (.ctorInfo v) => stack := stack ++ v.type.getUsedConstants
      | some (.recInfo v) => stack := stack ++ v.type.getUsedConstants
      | some (.inductInfo v) => stack := stack ++ v.type.getUsedConstants ++ v.ctors.toArray
      | none => throwError "Missing kernel declaration {c}"
    for a in axioms do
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
      unless visited.contains a do throwError "Missing proof dependency {a} in {n}"
    columns := columns.push visited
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
    if isProject n then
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
