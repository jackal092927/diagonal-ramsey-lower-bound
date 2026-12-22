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
`import all` loads the private part of every project module, so that the proofs of
imported project theorems and the project's generated auxiliary declarations are visible
to the dependency walk below.
-/

open Lean
set_option pp.fullNames true
set_option maxHeartbeats 0

-- Visit the kernel dependency graph once over ALL declarations of local modules,
-- including generated auxiliaries and private declarations. The walk follows types and
-- values through project declarations. A declaration of another module (Lean core or
-- Mathlib) contributes the axioms that Lean recorded for it when that module was compiled.
run_cmd do
  let env ← getEnv
  let isProject (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => (`Round2).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut todo : Array Name := #[]
  for (name, _) in env.constants do
    if isProject name then
      todo := todo.push name
  if todo.isEmpty then throwError "No project declarations found"
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack : Array Name := todo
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
  let imported := visited.toList.filter (fun c => !isProject c) |>.length
  IO.println s!"Audited {todo.size} project constants; {visited.size - imported} project and {imported} imported constants reachable"
  for n in axioms do
    IO.println s!"Reachable dependency {n}"
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Disallowed dependency {n}"
  IO.println "PASS transitive check of project axioms"

open Round2
#print Round2.Forces
#print Round2.R
#print Round2.threshold
#print Round2.normalized
#print Round2.Lower
#print Round2.FixedClaim
#print Round2.FamilyClaim
#print Round2.LimitClaim
#print Round2.F
#print Round2.B
#print Round2.C
#print Round2.xi
#print Round2.Tree.Occurs
#print Round2.Tree.Candidate
#print Round2.Tree.Selected
#print Round2.Laws
#print Round2.Slack
#print Round2.Outside
#print Round2.ExposureInputs
#print Round2.Sound
#print Round2.Cover
#print Round2.Cert

#check Round2.Tree.select
#print axioms Round2.Tree.select

#check Round2.Tree.replace
#print axioms Round2.Tree.replace

#check Round2.Tree.Selected.avoid
#print axioms Round2.Tree.Selected.avoid

#check Round2.Tree.inclusion_A
#print axioms Round2.Tree.inclusion_A

#check Round2.fixed_support
#print axioms Round2.fixed_support

#check Round2.Tree.integration_B
#print axioms Round2.Tree.integration_B

#check Round2.psi_grow
#print axioms Round2.psi_grow

#check Round2.restrict_bound
#print axioms Round2.restrict_bound

#check Round2.insert_event
#print axioms Round2.insert_event

#check Round2.large_family
#print axioms Round2.large_family

#check Round2.cap_bound
#print axioms Round2.cap_bound

#check Round2.fresh_estimate
#print axioms Round2.fresh_estimate

#check Round2.term_bound
#print axioms Round2.term_bound

#check Round2.exposure_7
#print axioms Round2.exposure_7

#check Round2.inputs_from_covers
#print axioms Round2.inputs_from_covers

#check Round2.simultaneous
#print axioms Round2.simultaneous

#check Round2.positive_good
#print axioms Round2.positive_good

#check Round2.R_least
#print axioms Round2.R_least

#check Round2.floor_bridge
#print axioms Round2.floor_bridge

#check Round2.lower_iff_colorings
#print axioms Round2.lower_iff_colorings

#check Round2.family_to_limit
#print axioms Round2.family_to_limit

#check Round2.degree_discount
#print axioms Round2.degree_discount

#check Round2.root_unique
#print axioms Round2.root_unique

#check Round2.xi_spec
#print axioms Round2.xi_spec

#check Round2.fixed_discounts
#print axioms Round2.fixed_discounts

#check Round2.fixed_rates
#print axioms Round2.fixed_rates

#check Round2.cert_fixed
#print axioms Round2.cert_fixed

#check Round2.cert_below
#print axioms Round2.cert_below

#check Round2.cert_exists
#print axioms Round2.cert_exists

#check Round2.fixed_of_family
#print axioms Round2.fixed_of_family

#check Round2.side_orders
#print axioms Round2.side_orders

#check Round2.order_cancellation
#print axioms Round2.order_cancellation

#check Round2.list_mass
#print axioms Round2.list_mass

#check Round2.all_heights
#print axioms Round2.all_heights

#check Round2.fixed_heights
#print axioms Round2.fixed_heights

#check Round2.tail_charge
#print axioms Round2.tail_charge

#check Round2.floor_factorial
#print axioms Round2.floor_factorial

#check Round2.intensity_limit
#print axioms Round2.intensity_limit

#check Round2.Aux.enlarge
#print axioms Round2.Aux.enlarge

#check Round2.Aux.pool_valid
#print axioms Round2.Aux.pool_valid

#check Round2.Aux.inclusion_pool
#print axioms Round2.Aux.inclusion_pool

#check Round2.Aux.lost_candidates
#print axioms Round2.Aux.lost_candidates

#check Round2.Aux.pool_mass
#print axioms Round2.Aux.pool_mass

#check Round2.paste_preserves
#print axioms Round2.paste_preserves

#check Round2.splice_preserves
#print axioms Round2.splice_preserves

#check Round2.split_pinned
#print axioms Round2.split_pinned

#check Round2.independent
#print axioms Round2.independent

#check Round2.Aux.event_price
#print axioms Round2.Aux.event_price

#check Round2.Aux.outside
#print axioms Round2.Aux.outside

#check Round2.Aux.outside_free
#print axioms Round2.Aux.outside_free

#check Round2.Aux.pair_price
#print axioms Round2.Aux.pair_price

#check Round2.Aux.laws
#print axioms Round2.Aux.laws

#check Round2.Aux.concrete_mass
#print axioms Round2.Aux.concrete_mass

#check Round2.Aux.positive_of_covers
#print axioms Round2.Aux.positive_of_covers
#print Round2.Aux.Counts

#check Round2.Edge.card_edges
#print axioms Round2.Edge.card_edges

#check Round2.Edge.block_overlap
#print axioms Round2.Edge.block_overlap

#check Round2.Edge.through
#print axioms Round2.Edge.through

#check Round2.Edge.codegree
#print axioms Round2.Edge.codegree

#check Round2.Edge.of_coloring
#print axioms Round2.Edge.of_coloring

#check Round2.Edge.near_bound
#print axioms Round2.Edge.near_bound

#check Round2.Edge.multi_bound
#print axioms Round2.Edge.multi_bound

#check Round2.Edge.counts
#print axioms Round2.Edge.counts

#check Round2.Rule.Record.bounded
#print axioms Round2.Rule.Record.bounded

#check Round2.Rule.Safe.short
#print axioms Round2.Rule.Safe.short

#check Round2.Rule.extract
#print axioms Round2.Rule.extract

#check Round2.Rule.ramsey
#print axioms Round2.Rule.ramsey

#check Round2.Rule.hereditary
#print axioms Round2.Rule.hereditary

#check Round2.Rule.local_intrinsic
#print axioms Round2.Rule.local_intrinsic

#check Round2.Rule.intrinsic_empty
#print axioms Round2.Rule.intrinsic_empty

#check Round2.Rule.measurable_intrinsic
#print axioms Round2.Rule.measurable_intrinsic

#check Round2.Params.finite_of_covers
#print axioms Round2.Params.finite_of_covers

#check Round2.Params.lower_of_covers
#print axioms Round2.Params.lower_of_covers

#print Round2.Rule.Record

#print Round2.Rule.Safe

#print Round2.Rule.Clear

#print Round2.Rule.intrinsic

#print Round2.Params.Numeric

#print Round2.Params.Single

#print Round2.Params.Pinned

#check Round2.Edge.ratio
#print axioms Round2.Edge.ratio

#check Round2.Edge.load_limit
#print axioms Round2.Edge.load_limit

#check Round2.Edge.overlap_decay
#print axioms Round2.Edge.overlap_decay

#check Round2.Edge.overlap_limit
#print axioms Round2.Edge.overlap_limit

#check Round2.Standard.local_bound
#print axioms Round2.Standard.local_bound

#check Round2.Standard.pay
#print axioms Round2.Standard.pay

#check Round2.Standard.slack
#print axioms Round2.Standard.slack

#check Round2.Standard.numeric
#print axioms Round2.Standard.numeric

#check Round2.Standard.fixed_reduction
#print axioms Round2.Standard.fixed_reduction

#check Round2.Standard.family_reduction
#print axioms Round2.Standard.family_reduction

#print Round2.Standard.params

#print Round2.Standard.scale

#print Round2.Standard.Covers

#check Round2.Rule.failure_minimal
#print axioms Round2.Rule.failure_minimal

#check Round2.Rule.Record.small
#print axioms Round2.Rule.Record.small

#check Round2.Rule.Walk.small
#print axioms Round2.Rule.Walk.small

#check Round2.Tree.select_meas
#print axioms Round2.Tree.select_meas

#check Round2.Tree.occurs_meas
#print axioms Round2.Tree.occurs_meas

#check Round2.split_valid
#print axioms Round2.split_valid

#check Round2.Aux.Marking.sound
#print axioms Round2.Aux.Marking.sound

#check Round2.Aux.exceptional_price
#print axioms Round2.Aux.exceptional_price

#check Round2.Aux.exceptional_sound
#print axioms Round2.Aux.exceptional_sound

#check Round2.Aux.Marking.finite_for_test
#print axioms Round2.Aux.Marking.finite_for_test

#check Round2.Aux.table_exists
#print axioms Round2.Aux.table_exists

#check Round2.Aux.table_covers
#print axioms Round2.Aux.table_covers

#check Round2.Aux.table_sound
#print axioms Round2.Aux.table_sound

#check Round2.Aux.enumeration_exists
#print axioms Round2.Aux.enumeration_exists

#check Round2.Aux.sum_items
#print axioms Round2.Aux.sum_items

#check Round2.Aux.cover_of_budget
#print axioms Round2.Aux.cover_of_budget

#check Round2.Params.ready
#print axioms Round2.Params.ready

#check Round2.Params.rank_injective
#print axioms Round2.Params.rank_injective

#check Round2.Standard.space
#print axioms Round2.Standard.space

#print Round2.Params.allTests

#print Round2.Params.terminal

#print Round2.Params.repeated

#print Round2.Aux.Table

#print Round2.Aux.Marking.make

#print Round2.Aux.ListOfTerms

#print Round2.Aux.Budget

#print Round2.Aux.localSum

#print Round2.Params.Scenario

#print Round2.Params.Enumerated

#print Round2.Params.Priced

#print Round2.Standard.LocalBound

#check Round2.Params.covered
#print axioms Round2.Params.covered

#check Round2.Standard.fixed_enumerated
#print axioms Round2.Standard.fixed_enumerated

#check Round2.Standard.family_enumerated
#print axioms Round2.Standard.family_enumerated

#check Round2.Standard.fixed_of_local
#print axioms Round2.Standard.fixed_of_local

#check Round2.Standard.family_of_local
#print axioms Round2.Standard.family_of_local

#check Round2.left_sum
#print axioms Round2.left_sum

#check Round2.rank_discount
#print axioms Round2.rank_discount

#check Round2.power_loss
#print axioms Round2.power_loss

#check Round2.minimum_integral
#print axioms Round2.minimum_integral

#check Round2.averaged_internal
#print axioms Round2.averaged_internal

#check Round2.averaged_leaf
#print axioms Round2.averaged_leaf

#check Round2.leaf_sum
#print axioms Round2.leaf_sum

#check Round2.branch_average
#print axioms Round2.branch_average

#check Round2.Standard.attachment
#print axioms Round2.Standard.attachment
#print Round2.Standard.Attachment

#check Round2.Standard.overhead_bound
#print axioms Round2.Standard.overhead_bound

#check Round2.Standard.terminal_tail
#print axioms Round2.Standard.terminal_tail

#check Round2.Standard.tag_tail
#print axioms Round2.Standard.tag_tail

#check Round2.Standard.rhs_small
#print axioms Round2.Standard.rhs_small

#check Round2.Standard.price_of_estimate
#print axioms Round2.Standard.price_of_estimate

#check Round2.Standard.fixed_of_estimate
#print axioms Round2.Standard.fixed_of_estimate

#check Round2.Standard.family_of_estimate
#print axioms Round2.Standard.family_of_estimate

#print Round2.Rule.exceptional

#print Round2.Rule.minimal

#print Round2.Rule.matchesAny

#print Round2.Aux.Marking.localSet

#print Round2.Aux.Marking.amount

#print Round2.Aux.Marking.qualified

#print Round2.Aux.supports

#print Round2.Aux.sizeCost

#print Round2.Aux.massCost

#print Round2.Standard.rho

#print Round2.Standard.rhs

#print Round2.Params.SumBound

#print Round2.Standard.EstimateD

#check Round2.Tree.Occurs.separate
#print axioms Round2.Tree.Occurs.separate

#check Round2.Tree.Occurs.partition
#print axioms Round2.Tree.Occurs.partition

#check Round2.Tree.Occurs.group_card
#print axioms Round2.Tree.Occurs.group_card

#check Round2.Tree.Occurs.arity_total
#print axioms Round2.Tree.Occurs.arity_total

#check Round2.Tree.Occurs.support_card
#print axioms Round2.Tree.Occurs.support_card

#check Round2.integral_disjoint
#print axioms Round2.integral_disjoint

#check Round2.integral_groups
#print axioms Round2.integral_groups

#check Round2.Aux.single_hit
#print axioms Round2.Aux.single_hit

#check Round2.Aux.Marking.integrated_factors
#print axioms Round2.Aux.Marking.integrated_factors

#check Round2.Aux.factor_bound
#print axioms Round2.Aux.factor_bound

#check Round2.datum_marginal
#print axioms Round2.datum_marginal

#check Round2.fair_singleton
#print axioms Round2.fair_singleton

#check Round2.tag_singleton
#print axioms Round2.tag_singleton

#check Round2.gate_integral
#print axioms Round2.gate_integral

#check Round2.minimum_slice
#print axioms Round2.minimum_slice

#check Round2.weighted_minimum
#print axioms Round2.weighted_minimum

#check Round2.Aux.Marking.link_price
#print axioms Round2.Aux.Marking.link_price

#check Round2.Aux.Marking.root_probability
#print axioms Round2.Aux.Marking.root_probability

#check Round2.Aux.Marking.root_price
#print axioms Round2.Aux.Marking.root_price

#check Round2.Aux.Marking.tree_price
#print axioms Round2.Aux.Marking.tree_price

#check Round2.Aux.cost_bound
#print axioms Round2.Aux.cost_bound

#check Round2.Standard.estimate_of_count
#print axioms Round2.Standard.estimate_of_count

#check Round2.Standard.fixed_of_count
#print axioms Round2.Standard.fixed_of_count

#check Round2.Standard.family_of_count
#print axioms Round2.Standard.family_of_count

#print Round2.Aux.Marking.factor

#print Round2.Aux.Marking.linkCost

#print Round2.Aux.Marking.rootCost

#print Round2.Aux.Marking.nodeCost

#print Round2.Aux.costSum

#print Round2.Standard.CountEstimate

#check Round2.position
#print axioms Round2.position

#check Round2.Tree.Occurs.positions
#print axioms Round2.Tree.Occurs.positions

#check Round2.Tree.Occurs.color_product
#print axioms Round2.Tree.Occurs.color_product

#check Round2.Aux.Marking.normalize_tree
#print axioms Round2.Aux.Marking.normalize_tree

#print Round2.Aux.Marking.shapeCost

#print Round2.Aux.Marking.attachmentCost

#check Round2.Aux.Marking.tag_price
#print axioms Round2.Aux.Marking.tag_price

#check Round2.Aux.Marking.mask_product
#print axioms Round2.Aux.Marking.mask_product

#check Round2.Aux.Marking.mask_total
#print axioms Round2.Aux.Marking.mask_total

#check Round2.Aux.Marking.accept_all
#print axioms Round2.Aux.Marking.accept_all

#check Round2.Aux.Marking.restore
#print axioms Round2.Aux.Marking.restore

#check Round2.Aux.Marking.switch_key
#print axioms Round2.Aux.Marking.switch_key

#check Round2.Aux.Table.realized
#print axioms Round2.Aux.Table.realized

#check Round2.Aux.Table.reduce
#print axioms Round2.Aux.Table.reduce

#check Round2.Aux.reduced_table
#print axioms Round2.Aux.reduced_table

#check Round2.Params.test_data
#print axioms Round2.Params.test_data

#check Round2.Params.all_masks
#print axioms Round2.Params.all_masks

#check Round2.Params.shape_bound
#print axioms Round2.Params.shape_bound

#check Round2.Standard.half_arity
#print axioms Round2.Standard.half_arity

#check Round2.Standard.normalized_tables
#print axioms Round2.Standard.normalized_tables

#check Round2.Params.options_le
#print axioms Round2.Params.options_le

#check Round2.Params.available_eq
#print axioms Round2.Params.available_eq

#check Round2.Params.attachment_eq
#print axioms Round2.Params.attachment_eq

#check Round2.Params.scale_count
#print axioms Round2.Params.scale_count

#check Round2.Params.clique_leaf
#print axioms Round2.Params.clique_leaf

#check Round2.Params.clique_internal
#print axioms Round2.Params.clique_internal

#check Round2.Standard.clique_attachment
#print axioms Round2.Standard.clique_attachment

#check Round2.Aux.Marking.uncharged
#print axioms Round2.Aux.Marking.uncharged

#check Round2.Params.parent_average
#print axioms Round2.Params.parent_average

#check Round2.Standard.regular_parent
#print axioms Round2.Standard.regular_parent

#print Round2.Aux.Marking.tagSet

#print Round2.Aux.Marking.maskPrice

#print Round2.Aux.Marking.key

#print Round2.Params.shapeSum

#print Round2.Params.options

#print Round2.Params.nominal

#print Round2.Params.attachmentPrice

#print Round2.Params.regular

#print Round2.Params.branchPrice

#print Round2.Ratio

#print Round2.Delete

#print Round2.Bound

#check Round2.Rule.Walk.append
#print axioms Round2.Rule.Walk.append

#check Round2.Rule.Walk.reverse
#print axioms Round2.Rule.Walk.reverse

#check Round2.Rule.Scarce.unique
#print axioms Round2.Rule.Scarce.unique

#check Round2.Rule.Clear.cross
#print axioms Round2.Rule.Clear.cross

#check Round2.Tree.graft_size
#print axioms Round2.Tree.graft_size

#check Round2.Tree.graft_tags
#print axioms Round2.Tree.graft_tags

#check Round2.Tree.graft_group
#print axioms Round2.Tree.graft_group

#check Round2.Tree.slot_group
#print axioms Round2.Tree.slot_group

#check Round2.Tree.root_support
#print axioms Round2.Tree.root_support

#check Round2.Tree.slot_support
#print axioms Round2.Tree.slot_support

#check Round2.Rule.Fan.distinct_branches
#print axioms Round2.Rule.Fan.distinct_branches

#check Round2.Rule.Fan.between
#print axioms Round2.Rule.Fan.between

#check Round2.Rule.Fan.join
#print axioms Round2.Rule.Fan.join

#check Round2.Rule.Record.unroll
#print axioms Round2.Rule.Record.unroll

#check Round2.Rule.Trace.full
#print axioms Round2.Rule.Trace.full

#check Round2.Rule.Trace.occurs
#print axioms Round2.Rule.Trace.occurs

#check Round2.Rule.Trace.multiple
#print axioms Round2.Rule.Trace.multiple

#check Round2.Rule.minimal_many
#print axioms Round2.Rule.minimal_many

#check Round2.Params.stopped_multiple
#print axioms Round2.Params.stopped_multiple

#check Round2.Params.exceptional_cases
#print axioms Round2.Params.exceptional_cases

#check Round2.Rule.span_bound
#print axioms Round2.Rule.span_bound

#check Round2.Rule.Joined.build
#print axioms Round2.Rule.Joined.build

#check Round2.Rule.Joined.peel
#print axioms Round2.Rule.Joined.peel

#check Round2.Rule.Walk.cover
#print axioms Round2.Rule.Walk.cover

#check Round2.Rule.minimal_cycle
#print axioms Round2.Rule.minimal_cycle

#check Round2.Tree.Occurs.family_joined
#print axioms Round2.Tree.Occurs.family_joined

#check Round2.Tree.Occurs.family_danger
#print axioms Round2.Tree.Occurs.family_danger

#check Round2.Rule.minimal_pair
#print axioms Round2.Rule.minimal_pair

#check Round2.Rule.cluster_or_pair
#print axioms Round2.Rule.cluster_or_pair

#check Round2.Params.obstruction
#print axioms Round2.Params.obstruction

#check Round2.legal_tag
#print axioms Round2.legal_tag

#check Round2.weight_avoid
#print axioms Round2.weight_avoid

#check Round2.weight_different
#print axioms Round2.weight_different

#check Round2.data_ae
#print axioms Round2.data_ae

#check Round2.Params.exceptional_ae
#print axioms Round2.Params.exceptional_ae

#check Round2.off_pin
#print axioms Round2.off_pin

#check Round2.Rule.cell_price
#print axioms Round2.Rule.cell_price

#check Round2.Rule.cells_price
#print axioms Round2.Rule.cells_price

#check Round2.Rule.moment
#print axioms Round2.Rule.moment

#check Round2.Rule.family_price
#print axioms Round2.Rule.family_price

#check Round2.Rule.many_single
#print axioms Round2.Rule.many_single

#check Round2.Rule.many_multiple
#print axioms Round2.Rule.many_multiple

#check Round2.Standard.moment_growth
#print axioms Round2.Standard.moment_growth

#check Round2.Standard.free_tail
#print axioms Round2.Standard.free_tail

#check Round2.Standard.overlap_tail
#print axioms Round2.Standard.overlap_tail

#check Round2.Params.touch_count
#print axioms Round2.Params.touch_count

#check Round2.Params.pin_overlap
#print axioms Round2.Params.pin_overlap

#check Round2.Params.many_bound
#print axioms Round2.Params.many_bound

#check Round2.Standard.many_tail
#print axioms Round2.Standard.many_tail

#check Round2.Rule.pair_cover
#print axioms Round2.Rule.pair_cover

#check Round2.Rule.cluster_cover
#print axioms Round2.Rule.cluster_cover

#check Round2.Rule.bySupport_sum
#print axioms Round2.Rule.bySupport_sum

#check Round2.Params.exceptional_bound
#print axioms Round2.Params.exceptional_bound

#check Round2.sum_cover
#print axioms Round2.sum_cover

#check Round2.Rule.peel_root
#print axioms Round2.Rule.peel_root

#check Round2.Rule.deficit
#print axioms Round2.Rule.deficit

#check Round2.Rule.tilted_insert
#print axioms Round2.Rule.tilted_insert

#check Round2.Rule.growing_sum
#print axioms Round2.Rule.growing_sum

#check Round2.Rule.cluster_tilt
#print axioms Round2.Rule.cluster_tilt

#check Round2.Rule.block_price
#print axioms Round2.Rule.block_price

#check Round2.Rule.span_inter_le
#print axioms Round2.Rule.span_inter_le

#check Round2.Rule.step_price
#print axioms Round2.Rule.step_price

#check Round2.Params.multi_count
#print axioms Round2.Params.multi_count

#check Round2.Params.extension_bound
#print axioms Round2.Params.extension_bound

#check Round2.Params.cluster_bound
#print axioms Round2.Params.cluster_bound

#check Round2.Standard.polylog_power
#print axioms Round2.Standard.polylog_power

#check Round2.Standard.cube_bound
#print axioms Round2.Standard.cube_bound

#check Round2.Standard.cap_exp
#print axioms Round2.Standard.cap_exp

#check Round2.Standard.cap_tail
#print axioms Round2.Standard.cap_tail

#check Round2.Standard.cluster_tail
#print axioms Round2.Standard.cluster_tail

#check Round2.Standard.exceptional_tail
#print axioms Round2.Standard.exceptional_tail

#check Round2.Edge.missing_cross
#print axioms Round2.Edge.missing_cross

#check Round2.Edge.options_count
#print axioms Round2.Edge.options_count

#check Round2.Edge.options_mem
#print axioms Round2.Edge.options_mem

#check Round2.Edge.square_price
#print axioms Round2.Edge.square_price

#check Round2.Edge.option_le
#print axioms Round2.Edge.option_le

#check Round2.Edge.twin_option
#print axioms Round2.Edge.twin_option

#check Round2.Edge.twin_bound
#print axioms Round2.Edge.twin_bound

#check Round2.Rule.duo_price
#print axioms Round2.Rule.duo_price

#check Round2.Rule.pair_order
#print axioms Round2.Rule.pair_order

#check Round2.Edge.second_heavy
#print axioms Round2.Edge.second_heavy

#check Round2.Edge.second_light
#print axioms Round2.Edge.second_light

#check Round2.Params.second_price
#print axioms Round2.Params.second_price

#check Round2.Params.pair_bound
#print axioms Round2.Params.pair_bound

#check Round2.Standard.twin_absorb
#print axioms Round2.Standard.twin_absorb

#check Round2.Standard.pair_tail
#print axioms Round2.Standard.pair_tail

#check Round2.Standard.exception_bound
#print axioms Round2.Standard.exception_bound

#check Round2.Params.split_shape
#print axioms Round2.Params.split_shape

#check Round2.Standard.count_of_marked
#print axioms Round2.Standard.count_of_marked

#check Round2.Standard.fixed_of_marked
#print axioms Round2.Standard.fixed_of_marked

#check Round2.Standard.family_of_marked
#print axioms Round2.Standard.family_of_marked

#print Round2.Rule.Trace

#print Round2.Rule.Many

#print Round2.Rule.PairCase

#print Round2.Rule.Cluster

#print Round2.Rule.Obstruction

#print Round2.Rule.shade

#print Round2.Rule.weight

#print Round2.Rule.pairs

#print Round2.Rule.clusters

#print Round2.Params.manySum

#print Round2.Params.pairSum

#print Round2.Params.clusterSum

#print Round2.Params.exceptionSum

#print Round2.Rule.roots

#print Round2.Rule.tilted

#print Round2.Rule.stepPrice

#print Round2.Params.stepCap

#print Round2.Edge.twinCap

#print Round2.Params.markedSum

#print Round2.Standard.markedBudget

#print Round2.Standard.MarkedEstimate

-- Weighted enumeration and final conclusions.
#print Round2.Rates.Margin
#print Round2.Params.crowded
#print Round2.Params.Rare
#print Round2.Params.BranchInputs
#print Round2.Packet.Pays
#print Round2.Packet.forest
#print Round2.Params.sides
#print Round2.Params.path
#print Round2.Params.library
#print Round2.Aux.Marking.signature
#print Round2.Params.Frame
#print Round2.Params.treeFee
#print Round2.Params.testSum

#check Round2.Cert.zpos
#print axioms Round2.Cert.zpos

#check Round2.Cert.bonus_ge
#print axioms Round2.Cert.bonus_ge

#check Round2.Cert.beta_pos
#print axioms Round2.Cert.beta_pos

#check Round2.Cert.cpos
#print axioms Round2.Cert.cpos

#check Round2.Cert.goodA_lt
#print axioms Round2.Cert.goodA_lt

#check Round2.Cert.goodA_pos
#print axioms Round2.Cert.goodA_pos

#check Round2.Cert.broad_pos
#print axioms Round2.Cert.broad_pos

#check Round2.Cert.margin
#print axioms Round2.Cert.margin

#check Round2.Cert.pathMax_nn
#print axioms Round2.Cert.pathMax_nn

#check Round2.Cert.path_eq
#print axioms Round2.Cert.path_eq

#check Round2.Catalog.gather_pay
#print axioms Round2.Catalog.gather_pay

#check Round2.Params.Frame.branch_pay
#print axioms Round2.Params.Frame.branch_pay

#check Round2.Params.Frame.side_pay
#print axioms Round2.Params.Frame.side_pay

#check Round2.averaged_nn
#print axioms Round2.averaged_nn

#check Round2.averaged_le_one
#print axioms Round2.averaged_le_one

#check Round2.averaged_mono
#print axioms Round2.averaged_mono

#check Round2.Params.branch_nn
#print axioms Round2.Params.branch_nn

#check Round2.Params.branch_le
#print axioms Round2.Params.branch_le

#check Round2.Params.branch_mono
#print axioms Round2.Params.branch_mono

#check Round2.Standard.inputs
#print axioms Round2.Standard.inputs

#check Round2.Catalog.total
#print axioms Round2.Catalog.total

#check Round2.Catalog.mixed_bound
#print axioms Round2.Catalog.mixed_bound

#check Round2.Params.factor_nn
#print axioms Round2.Params.factor_nn

#check Round2.Params.bump_nn
#print axioms Round2.Params.bump_nn

#check Round2.Params.discount_nn
#print axioms Round2.Params.discount_nn

#check Round2.Params.all_bound
#print axioms Round2.Params.all_bound

#check Round2.Params.clean_bound
#print axioms Round2.Params.clean_bound

#check Round2.Params.dirty_bound
#print axioms Round2.Params.dirty_bound

#check Round2.Params.BranchInputs.pos
#print axioms Round2.Params.BranchInputs.pos

#check Round2.Params.BranchInputs.factor_eq
#print axioms Round2.Params.BranchInputs.factor_eq

#check Round2.Params.BranchInputs.bump_sum
#print axioms Round2.Params.BranchInputs.bump_sum

#check Round2.Params.BranchInputs.opt_sum
#print axioms Round2.Params.BranchInputs.opt_sum

#check Round2.Params.BranchInputs.all_branch
#print axioms Round2.Params.BranchInputs.all_branch

#check Round2.Params.BranchInputs.clean_sum
#print axioms Round2.Params.BranchInputs.clean_sum

#check Round2.Params.BranchInputs.dirty_sum
#print axioms Round2.Params.BranchInputs.dirty_sum

#check Round2.Edge.star_le
#print axioms Round2.Edge.star_le

#check Round2.Edge.outside_le
#print axioms Round2.Edge.outside_le

#check Round2.Edge.outside_of
#print axioms Round2.Edge.outside_of

#check Round2.Params.crowded_size
#print axioms Round2.Params.crowded_size

#check Round2.Params.irregular_count
#print axioms Round2.Params.irregular_count

#check Round2.Tree.below_trans
#print axioms Round2.Tree.below_trans

#check Round2.Tree.compare
#print axioms Round2.Tree.compare

#check Round2.Tree.child_down
#print axioms Round2.Tree.child_down

#check Round2.Tree.first_child
#print axioms Round2.Tree.first_child

#check Round2.Tree.self_down
#print axioms Round2.Tree.self_down

#check Round2.Tree.in_down
#print axioms Round2.Tree.in_down

#check Round2.Tree.down_split
#print axioms Round2.Tree.down_split

#check Round2.Tree.Occurs.root_down
#print axioms Round2.Tree.Occurs.root_down

#check Round2.Tree.Occurs.child_lt
#print axioms Round2.Tree.Occurs.child_lt

#check Round2.Tree.Occurs.sibling_unique
#print axioms Round2.Tree.Occurs.sibling_unique

#check Round2.Tree.Occurs.distinct_down
#print axioms Round2.Tree.Occurs.distinct_down

#check Round2.Tree.Occurs.not_child
#print axioms Round2.Tree.Occurs.not_child

#check Round2.Tree.Occurs.down_lt
#print axioms Round2.Tree.Occurs.down_lt

#check Round2.Tree.Occurs.above_split
#print axioms Round2.Tree.Occurs.above_split

#check Round2.Enclosure.avg_poly
#print axioms Round2.Enclosure.avg_poly

#check Round2.Enclosure.exp_bracket
#print axioms Round2.Enclosure.exp_bracket

#check Round2.Enclosure.step
#print axioms Round2.Enclosure.step

#check Round2.Enclosure.bracket_C
#print axioms Round2.Enclosure.bracket_C

#check Round2.Enclosure.bracket_B
#print axioms Round2.Enclosure.bracket_B

#check Round2.Enclosure.log_lo
#print axioms Round2.Enclosure.log_lo

#check Round2.Enclosure.log_hi
#print axioms Round2.Enclosure.log_hi

#check Round2.Enclosure.left_sign
#print axioms Round2.Enclosure.left_sign

#check Round2.Enclosure.right_sign
#print axioms Round2.Enclosure.right_sign

#check Round2.Enclosure.xi_interval
#print axioms Round2.Enclosure.xi_interval

#check Round2.Enclosure.gain_interval
#print axioms Round2.Enclosure.gain_interval

#check Round2.Params.scale_factor
#print axioms Round2.Params.scale_factor

#check Round2.Params.treeFee_nn
#print axioms Round2.Params.treeFee_nn

#check Round2.Params.Frame.fee_expand
#print axioms Round2.Params.Frame.fee_expand

#check Round2.Params.Frame.positive_size
#print axioms Round2.Params.Frame.positive_size

#check Round2.Params.Frame.repeat_size
#print axioms Round2.Params.Frame.repeat_size

#check Round2.Params.Frame.repeat_penalty
#print axioms Round2.Params.Frame.repeat_penalty

#check Round2.Params.Frame.terminal_penalty
#print axioms Round2.Params.Frame.terminal_penalty

#check Round2.Params.Frame.shape_fee
#print axioms Round2.Params.Frame.shape_fee

#check Round2.Params.Frame.inside
#print axioms Round2.Params.Frame.inside

#check Round2.Params.Frame.path_parent
#print axioms Round2.Params.Frame.path_parent

#check Round2.Params.Frame.outside_root
#print axioms Round2.Params.Frame.outside_root

#check Round2.Params.Frame.above_lt
#print axioms Round2.Params.Frame.above_lt

#check Round2.Params.Frame.outside
#print axioms Round2.Params.Frame.outside

#check Round2.Params.Frame.whole
#print axioms Round2.Params.Frame.whole

#check Round2.Aux.Marking.clear_iff
#print axioms Round2.Aux.Marking.clear_iff

#check Round2.Params.get_frame
#print axioms Round2.Params.get_frame

#check Round2.Params.fee_nn
#print axioms Round2.Params.fee_nn

#check Round2.Params.subtree_nn
#print axioms Round2.Params.subtree_nn

#check Round2.Params.outside_nn
#print axioms Round2.Params.outside_nn

#check Round2.Params.Frame.tag_fee
#print axioms Round2.Params.Frame.tag_fee

#check Round2.Params.Frame.plain
#print axioms Round2.Params.Frame.plain

#check Round2.Params.Frame.clean_fee
#print axioms Round2.Params.Frame.clean_fee

#check Round2.Catalog.forest_pay_inst
#print axioms Round2.Catalog.forest_pay_inst

#check Round2.Catalog.merge_image
#print axioms Round2.Catalog.merge_image

#check Round2.Catalog.all_pay
#print axioms Round2.Catalog.all_pay

#check Round2.Catalog.clean_pay
#print axioms Round2.Catalog.clean_pay

#check Round2.Catalog.mixed_pay
#print axioms Round2.Catalog.mixed_pay

#check Round2.Params.marked_bound_all
#print axioms Round2.Params.marked_bound_all

#check Round2.Standard.marked_estimate
#print axioms Round2.Standard.marked_estimate

#check Round2.Standard.count_estimate
#print axioms Round2.Standard.count_estimate

#check Round2.Standard.estimate_D
#print axioms Round2.Standard.estimate_D

#check Round2.Standard.lower_of_cert
#print axioms Round2.Standard.lower_of_cert

#check Round2.Packet.nn
#print axioms Round2.Packet.nn

#check Round2.Packet.Pays.weaken
#print axioms Round2.Packet.Pays.weaken

#check Round2.Packet.cover
#print axioms Round2.Packet.cover

#check Round2.Packet.tab_mass
#print axioms Round2.Packet.tab_mass

#check Round2.Packet.tab_pay
#print axioms Round2.Packet.tab_pay

#check Round2.Packet.pick_mass
#print axioms Round2.Packet.pick_mass

#check Round2.Packet.pick_pay
#print axioms Round2.Packet.pick_pay

#check Round2.Packet.both_mass
#print axioms Round2.Packet.both_mass

#check Round2.Packet.Pays.left
#print axioms Round2.Packet.Pays.left

#check Round2.Packet.Pays.right
#print axioms Round2.Packet.Pays.right

#check Round2.Packet.point_mass
#print axioms Round2.Packet.point_mass

#check Round2.Packet.point_pay
#print axioms Round2.Packet.point_pay

#check Round2.Packet.send_mass
#print axioms Round2.Packet.send_mass

#check Round2.Packet.Pays.send
#print axioms Round2.Packet.Pays.send

#check Round2.Packet.pair_mass
#print axioms Round2.Packet.pair_mass

#check Round2.Packet.Pays.pair
#print axioms Round2.Packet.Pays.pair

#check Round2.Packet.forest_all
#print axioms Round2.Packet.forest_all

#check Round2.Packet.forest_mass
#print axioms Round2.Packet.forest_mass

#check Round2.Packet.positive_mass
#print axioms Round2.Packet.positive_mass

#check Round2.Packet.forest_pay
#print axioms Round2.Packet.forest_pay

#check Round2.Params.context_sum
#print axioms Round2.Params.context_sum

#check Round2.Params.path_bound
#print axioms Round2.Params.path_bound

#check Round2.Params.marked_bound
#print axioms Round2.Params.marked_bound

#check Round2.Params.library_bound
#print axioms Round2.Params.library_bound

#check Round2.Params.Frame.join_pay
#print axioms Round2.Params.Frame.join_pay

#check Round2.Params.Frame.side_group
#print axioms Round2.Params.Frame.side_group

#check Round2.Params.Frame.path_pay
#print axioms Round2.Params.Frame.path_pay

#check Round2.Params.Frame.library_pay
#print axioms Round2.Params.Frame.library_pay

#check Round2.Tree.full_split
#print axioms Round2.Tree.full_split

#check Round2.Tree.Occurs.siblings_off
#print axioms Round2.Tree.Occurs.siblings_off

#check Round2.Tree.Occurs.child_off
#print axioms Round2.Tree.Occurs.child_off

#check Round2.Tree.Occurs.prod_inside
#print axioms Round2.Tree.Occurs.prod_inside

#check Round2.Tree.Occurs.prod_around
#print axioms Round2.Tree.Occurs.prod_around

#check Round2.Tree.Occurs.color_child
#print axioms Round2.Tree.Occurs.color_child

#check Round2.Tree.Occurs.color_parent
#print axioms Round2.Tree.Occurs.color_parent

#check Round2.Aux.Marking.side_inj
#print axioms Round2.Aux.Marking.side_inj

#check Round2.Aux.Marking.flatten
#print axioms Round2.Aux.Marking.flatten

#check Round2.Aux.Marking.combine_eq
#print axioms Round2.Aux.Marking.combine_eq

#check Round2.Aux.Marking.stamp_side
#print axioms Round2.Aux.Marking.stamp_side

#check Round2.Aux.Marking.stamp_full
#print axioms Round2.Aux.Marking.stamp_full

#check Round2.Aux.Marking.stamp_up
#print axioms Round2.Aux.Marking.stamp_up

#check Round2.Params.old_cap
#print axioms Round2.Params.old_cap

#check Round2.Standard.crowd_fraction
#print axioms Round2.Standard.crowd_fraction

#check Round2.Standard.regular_width
#print axioms Round2.Standard.regular_width

#check Round2.Standard.rare_eventually
#print axioms Round2.Standard.rare_eventually

#check Round2.Packet.pick₂_mass
#print axioms Round2.Packet.pick₂_mass

#check Round2.Params.sides_bound
#print axioms Round2.Params.sides_bound

#check Round2.Params.tags_le
#print axioms Round2.Params.tags_le

#check Round2.Params.joinPath_bound
#print axioms Round2.Params.joinPath_bound

#check Round2.Params.context_cost
#print axioms Round2.Params.context_cost

#check Round2.Aux.Marking.condition_eq
#print axioms Round2.Aux.Marking.condition_eq

#check Round2.Aux.Marking.row_inj
#print axioms Round2.Aux.Marking.row_inj

#check Round2.Aux.Marking.key_of_signature
#print axioms Round2.Aux.Marking.key_of_signature

#check Round2.Params.slice_inj
#print axioms Round2.Params.slice_inj

#check Round2.Params.slice_bound
#print axioms Round2.Params.slice_bound

#check Round2.Params.test_bound
#print axioms Round2.Params.test_bound

#check Round2.Params.terminal_sum
#print axioms Round2.Params.terminal_sum

#check Round2.Params.repeated_sum
#print axioms Round2.Params.repeated_sum

#check Round2.fixed_lower
#print axioms Round2.fixed_lower

#check Round2.family_lower
#print axioms Round2.family_lower

#check Round2.limit_lower
#print axioms Round2.limit_lower

#check Round2.diagonal_ramsey_fixed
#print axioms Round2.diagonal_ramsey_fixed

#check Round2.diagonal_ramsey_family
#print axioms Round2.diagonal_ramsey_family

#check Round2.diagonal_ramsey_liminf
#print axioms Round2.diagonal_ramsey_liminf

#check Round2.equation_14
#print axioms Round2.equation_14

#check Round2.diagonal_ramsey_graphs
#print axioms Round2.diagonal_ramsey_graphs

#check Round2.diagonal_ramsey_graphs_family
#print axioms Round2.diagonal_ramsey_graphs_family

#check Round2.decimal_lower
#print axioms Round2.decimal_lower
