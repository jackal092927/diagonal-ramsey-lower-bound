module

public import Round2.Groups

@[expose] public section

namespace Round2
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]
  {I : Finset E} {f : Data E → ℝ}

theorem Aux.disjoint_integral {a : Aux E} (hd : Disjoint I a.supp)
    (hf : Measurable f) (hl : Depends I f) :
    (∫ w in a.event, f w ∂draw E n) = (∫ w, f w ∂draw E n) * (draw E n).real a.event := by
  have hp : Depends a.supp (a.event.indicator (1 : Data E → ℝ)) := by
    intro x y h
    have he : x ∈ a.event ↔ y ∈ a.event := ⟨a.event_local h, a.event_local h.symm⟩
    by_cases a1 : x ∈ a.event
    · simp [a1,he.mp a1]
    · simp [a1,mt he.mpr a1]
  rw [← integral_indicator a.measurable,← integral_indicator_one a.measurable,
    ← integral_disjoint hd hf (measurable_one.indicator a.measurable) hl hp]
  apply integral_congr_ae
  filter_upwards with w
  by_cases h : w ∈ a.event <;> simp [h]

theorem Aux.single_hit_price (a : Aux E) (h0 : 0 ≤ a.threshold) (h1 : a.threshold ≤ 1/3)
    (hit : (a.supp ∩ I).card ≤ 1) :
    (draw E n).real ({a with block := a.block \ I} : Aux E).event ≤ 3 * (draw E n).real a.event := by
  let b := {a with block := a.block \ I}
  have he : b.supp = a.supp \ I := (erase_sdiff_comm _ _ _).symm
  have ht : a.threshold ≤ 1 := by linarith
  let r := (1-a.threshold)/2
  have hr : (1/3:ℝ) ≤ r := by unfold r; linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by unfold r; linarith
  rw [event_price b h0 ht,event_price a h0 ht,he]
  have hb := card_sdiff_add_card_inter a.supp I
  change r^(a.supp \ I).card ≤ 3 * r^a.supp.card
  have hlo : (1/3:ℝ) ≤ r^(a.supp ∩ I).card :=
    hr.trans (by simpa using pow_le_pow_of_le_one hr0 hr1 hit)
  rw [← hb,pow_add]
  linarith only [mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0 (a.supp \ I).card)]

/-- The factor three is charged once for the whole integrand even when the
hit belongs to two blocks. All coordinates used by f are in I. -/
theorem Aux.single_hit (a : Aux E) (h0 : 0 ≤ a.threshold) (h1 : a.threshold ≤ 1/3)
    (hit : (a.supp ∩ I).card ≤ 1) (hf : Measurable f) (hl : Depends I f)
    (hn : ∀ w, 0 ≤ f w) (hi : Integrable f (draw E n)) :
    (∫ w, f w ∂cond (draw E n) a.event) ≤ 3 * ∫ w, f w ∂draw E n := by
  let b := {a with block := a.block \ I}
  have he : b.supp = a.supp \ I := (erase_sdiff_comm _ _ _).symm
  have sub : a.event ⊆ b.event := by
    intro w hw x hx
    rw [he] at hx
    exact hw x (mem_sdiff.mp hx).1
  have dis : Disjoint I b.supp := by rw [he]; exact disjoint_sdiff
  have hp : 0 < (draw E n).real a.event := by
    rw [event_price a h0 (by linarith)]
    exact pow_pos (by linarith) _
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change ((draw E n).real a.event)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ hp]
  have ha : (∫ w in a.event, f w ∂draw E n) ≤ ∫ w in b.event, f w ∂draw E n :=
    setIntegral_mono_set hi.integrableOn (.of_forall hn) (.of_forall sub)
  rw [disjoint_integral dis hf hl] at ha
  have hb := mul_le_mul_of_nonneg_left (a.single_hit_price (n := n) h0 h1 hit)
    (integral_nonneg (μ := draw E n) hn)
  exact ha.trans (hb.trans (le_of_eq (by ring)))

end
end Round2
