module

public import Round2.Product
public import Round2.CandidateMass

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
namespace Round2
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E] [DecidableEq E] {K : Geometry E V}
  {n : ℕ} [NeZero n]

/-- Conditional change of coordinates for an arbitrary measurable event S.
In particular S may be a selection event. The first copy is conditioned on
the pin alone. The second copy always has the original law. -/
theorem split_pinned (I : Finset E) {P S : Set (Data E)}
    (hp : MeasurableSet P) (hs : MeasurableSet S)
    (hl : Local I (fun w => w ∈ P)) :
    (draw E n).real (P ∩ S) =
      (draw E n).real P * ((cond (draw E n) P).prod (draw E n)).real (merge I ⁻¹' S) := by
  let μ := draw E n
  have he : merge I ⁻¹' (P ∩ S) = (merge I ⁻¹' S) ∩ (P ×ˢ Set.univ) := by
    ext w
    have hw : Agree I (merge I w) w.1 := splice_in
    exact ⟨fun h => ⟨h.2, hl hw h.1, Set.mem_univ _⟩, fun h => ⟨hl hw.symm h.2.1, h.1⟩⟩
  have h := map_measureReal_apply (μ := μ.prod μ) (merge_meas I) (hp.inter hs)
  rw [show (μ.prod μ).map (merge I) = μ from splice_preserves I n, he,
    ← measureReal_restrict_apply (hs.preimage (merge_meas I)),
    ← Measure.restrict_prod_eq_prod_univ] at h
  have hc : μ P • cond μ P = μ.restrict P := by
    ext T ht
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter hp,
      Measure.restrict_apply ht, Set.inter_comm]
  rw [← hc, Measure.prod_smul_left, measureReal_def, measureReal_def,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul] at h
  exact h

namespace Aux

def cylinder (a : Aux E) : Set Datum := {a.color} ×ˢ (Set.Ioi a.threshold ×ˢ Set.univ)

omit [Fintype E] [DecidableEq E] in
theorem cylinder_meas (a : Aux E) : MeasurableSet a.cylinder :=
  (measurableSet_singleton _).prod (measurableSet_Ioi.prod MeasurableSet.univ)

omit [Fintype E] in
theorem event_as_pi (a : Aux E) :
    a.event = Data.coords ⁻¹' ((a.supp : Set E).pi fun _ => a.cylinder) := by
  ext w
  simp [event, cylinder, Data.coords, Set.mem_pi]

omit [Fintype E] in
theorem measurable (a : Aux E) : MeasurableSet a.event := by
  rw [event_as_pi]
  exact (MeasurableSet.pi a.supp.countable_toSet (fun _ _ => a.cylinder_meas)).preimage coords_meas

omit [Fintype E] in
theorem event_local (a : Aux E) : Local a.supp (fun w => w ∈ a.event) := by
  intro w y h hw x hx
  have e := h x hx
  rw [← e.1, ← e.2.1]
  exact hw x hx

omit [Fintype E] [DecidableEq E] in
theorem cylinder_price (a : Aux E) (h0 : 0 ≤ a.threshold) (h1 : a.threshold ≤ 1) :
    (datumLaw n).real a.cylinder = (1 - a.threshold) / 2 := by
  rw [measureReal_def, datumLaw, cylinder, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, fair, uniformOn_univ, Measure.count_singleton, weightLaw,
    Measure.restrict_apply measurableSet_Ioi, Set.inter_comm, Set.Ioc_inter_Ioi,
    max_eq_right h0, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
  norm_num
  ring

theorem event_price (a : Aux E) (h0 : 0 ≤ a.threshold) (h1 : a.threshold ≤ 1) :
    (draw E n).real a.event = ((1 - a.threshold) / 2)^a.supp.card := by
  rw [draw, map_measureReal_apply pack_meas a.measurable, event_as_pi, ← Set.preimage_comp]
  change (Measure.pi fun _ : E => datumLaw n).real
    ((a.supp : Set E).pi fun _ => a.cylinder) = _
  rw [measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp only [← measureReal_def, cylinder_price a h0 h1, prod_const]

variable {U : Finset E} {B : Finset (Aux E)} {G : Finset E → Set (Data E)}

omit [Fintype E] in
theorem joint_meas (hm : MeasurableSet (G U)) :
    MeasurableSet (joint (system K) G U B) := by
  have he : joint (system K) G U B = G U ∩ ⋂ a : B, (a.val.event)ᶜ := by
    ext w
    simp [joint, system]
  rw [he]
  exact hm.inter (MeasurableSet.iInter (fun a => a.val.measurable.compl))

omit [Fintype E] in
theorem valid_local (loc : ∀ U, Local U (fun w => w ∈ G U)) (h : Valid K U B) :
    Local U (fun w => w ∈ joint (system K) G U B) := by
  have e : retain supp U B = B := filter_true_of_mem (fun a ha => (h.each a ha).2.2.2.1)
  simpa only [e] using joint_local (K := K) loc U B

theorem outside (K : Geometry E V) (n : ℕ) [NeZero n]
    (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W)
    (loc : ∀ U, Local U (fun w => w ∈ G U)) (gm : ∀ U, MeasurableSet (G U)) :
    Outside (system K) (draw E n) G := by
  refine ⟨her, ?_, ?_⟩
  · intro a U B valid hd
    exact independent hd a.measurable (joint_meas (gm U)) a.event_local (valid_local loc valid)
  · intro a b U B valid hd
    refine independent hd (a.measurable.inter b.measurable) (joint_meas (gm U))
      ?_ (valid_local loc valid)
    intro w y h hw
    exact ⟨a.event_local (fun x hx => h _ (mem_union_left _ hx)) hw.1,
      b.event_local (fun x hx => h _ (mem_union_right _ hx)) hw.2⟩

theorem outside_free (K : Geometry E V) (n : ℕ) [NeZero n] :
    Outside (system K) (draw E n) (trivialEvent E (Data E)) :=
  outside K n (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)
    (fun _ => MeasurableSet.univ)

end Aux
end
end Round2
