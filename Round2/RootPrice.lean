module

public import Round2.NodePrice

@[expose] public section

open Finset MeasureTheory Real
namespace Round2.Aux.Marking
noncomputable section
open scoped Classical
variable {E V : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]
  {K : Geometry E V} {B : Finset (Aux E)} {w : Data E}
  {d : Marking E} {U W : Finset E} {s : Scale}

def rootThreshold (d : Marking E) := if d.test.terminal then d.test.p else 0

def rootEvent (d : Marking E) : Set (Data E) :=
  {z | ∀ v ∈ d.tree.group 0, z.color v = d.tree.color 0 ∧ d.rootThreshold < z.weight v}

omit [Fintype E] in
theorem root_cube (d : Marking E) :
    d.rootEvent = Data.coords ⁻¹' ((d.tree.group 0 : Set E).pi fun _ =>
      ({d.tree.color 0} : Set Bool) ×ˢ (Set.Ioi d.rootThreshold ×ˢ Set.univ)) := by
  ext z
  simp [rootEvent,Data.coords,Set.mem_pi]

omit [Fintype E] in
theorem root_meas (d : Marking E) : MeasurableSet d.rootEvent := by
  rw [root_cube]
  exact (MeasurableSet.pi (d.tree.group 0).countable_toSet (fun _ _ =>
    (measurableSet_singleton _).prod (measurableSet_Ioi.prod MeasurableSet.univ))).preimage coords_meas

def rootCost (d : Marking E) := ((1-d.rootThreshold)/2)^(d.tree.group 0).card

theorem root_probability (h0 : 0 ≤ d.test.p) (h1 : d.test.p ≤ 1) :
    (draw E n).real d.rootEvent = d.rootCost := by
  let a : Aux E := ⟨∅,d.tree.link 0,d.tree.color 0,d.rootThreshold⟩
  have ha : 0 ≤ a.threshold := by change 0 ≤ d.rootThreshold; unfold rootThreshold; split <;> linarith
  have hb : a.threshold ≤ 1 := by change d.rootThreshold ≤ 1; unfold rootThreshold; split <;> linarith
  rw [draw,map_measureReal_apply pack_meas d.root_meas,root_cube,← Set.preimage_comp]
  change (Measure.pi fun _ : E => datumLaw n).real
    ((d.tree.group 0 : Set E).pi fun _ => a.cylinder) = _
  rw [measureReal_def,Measure.pi_pi_finset,ENNReal.toReal_prod]
  simp only [← measureReal_def,cylinder_price a ha hb,prod_const]
  rfl

theorem root_price (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (h0 : 0 ≤ d.test.p) (h1 : d.test.p ≤ 1) :
    (∫ z, d.factor s 0 z ∂draw E n) ≤ d.rootCost := by
  have he : d.tree.group 0 ∩ d.Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    exact (only_link lg o o.root h).1 rfl
  have hm : Measurable (d.factor s 0) := measurable_factor s (fun h => (h rfl).elim)
  have hi : Integrable (d.factor s 0) (draw E n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with z
    by_cases h : z ∈ d.accepts 0 <;> simp [factor,h,he,rebate]
  rw [← root_probability (n := n) h0 h1, ← integral_indicator_one d.root_meas]
  have a : ∀ᵐ z ∂draw E n, ∀ v : E, z.weight v ∈ Set.Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr weight_ae
  apply integral_mono_ae hi ((integrable_const _).indicator d.root_meas)
  filter_upwards [a] with z hz
  by_cases h : z ∈ d.accepts 0
  · have hmem : z ∈ d.rootEvent := by
      intro e he
      refine ⟨h.1 e he,?_⟩
      unfold rootThreshold
      split
      · exact h.2.2 rfl ‹_› e he
      · exact (hz e).1
    simp [factor,h,he,rebate,hmem]
    exact le_rfl
  · rw [factor,Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

def nodeCost (d : Marking E) (s : Scale) (n i : ℕ) :=
  if i = 0 then d.rootCost else d.linkCost s n i

theorem tree_price (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (h0 : 0 ≤ d.test.p) (h1 : d.test.p ≤ 1) (ha : 0 ≤ s.alpha) :
    (∏ i ∈ d.tree.nodes, ∫ z, d.factor s i z ∂draw E n) ≤
      ∏ i ∈ d.tree.nodes, d.nodeCost s n i := by
  refine prod_le_prod₀ (fun i _ => integral_nonneg (factor_nonneg s d i)) ?_
  intro i hi
  unfold nodeCost
  split
  · subst i; exact root_price lg o h0 h1
  · exact link_price lg o hi ‹_› ha

end
end Round2.Aux.Marking
