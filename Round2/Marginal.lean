module

public import Round2.GroupSum

@[expose] public section

namespace Round2
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]

theorem datum_marginal (v : E) :
    (draw E n).map (fun w => w.coords v) = datumLaw n := by
  have h : Measurable (fun w : Data E => w.coords v) := (measurable_pi_apply v).comp coords_meas
  rw [draw,Measure.map_map h pack_meas]
  change (Measure.pi fun _ : E => datumLaw n).map (Function.eval v) = _
  rw [Measure.pi_map_eval]
  simp

theorem fair_singleton (c : Bool) : fair.real {c} = 1/2 := by
  rw [fair,measureReal_def,uniformOn_univ,Measure.count_singleton]
  norm_num

omit [NeZero n] in
theorem tag_singleton (j : ℕ) (hj : j ∈ Ico 1 (n+1)) :
    (tagLaw n).real {j} = 1 / n := by
  rw [tagLaw, measureReal_def, ← coe_Ico, ← coe_singleton, uniformOn_apply_finset,
    inter_eq_right.mpr (singleton_subset_iff.mpr hj), card_singleton, Nat.card_Ico]
  simp

def gate (c : Bool) (L : Set ℕ) (g : ℝ → ℝ) (d : Datum) : ℝ :=
  ({c} : Set Bool).indicator 1 d.1 * (g d.2.1 * L.indicator 1 d.2.2)

theorem gate_meas (c : Bool) (L : Set ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (gate c L g) := by
  have hL := (Set.to_countable L).measurableSet
  exact ((measurable_one.indicator (measurableSet_singleton c)).comp measurable_fst).mul
    ((hg.comp measurable_snd.fst).mul ((measurable_one.indicator hL).comp measurable_snd.snd))

theorem gate_integral (v : E) (c : Bool) (L : Set ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ w, gate c L g (w.coords v) ∂draw E n) =
      1/2 * ((∫ t, g t ∂weightLaw) * (tagLaw n).real L) := by
  have h : Measurable (fun w : Data E => w.coords v) := (measurable_pi_apply v).comp coords_meas
  rw [← integral_map h.aemeasurable (gate_meas c L hg).aestronglyMeasurable,datum_marginal]
  unfold datumLaw gate
  rw [integral_prod_mul (({c} : Set Bool).indicator (1 : Bool → ℝ))
    (fun p : ℝ × ℕ => g p.1 * L.indicator 1 p.2),integral_prod_mul g (L.indicator 1),integral_indicator_one (measurableSet_singleton _),
    integral_indicator_one (Set.to_countable L).measurableSet, fair_singleton]

theorem weight_ae (v : E) : ∀ᵐ w ∂draw E n, w.weight v ∈ Set.Ioc (0:ℝ) 1 := by
  have h : Measurable (fun w : Data E => w.coords v) := (measurable_pi_apply v).comp coords_meas
  have a : ∀ᵐ w ∂(draw E n).map (fun w => w.coords v), w.2.1 ∈ Set.Ioc (0:ℝ) 1 := by
    rw [datum_marginal]
    exact Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc))
  exact ae_of_ae_map h.aemeasurable a

/-- Fubini at a specified entering edge. The other coordinates are charged
by the exact cylinder price. The test at the pivot may be relaxed to an
bounded nonnegative measurable weight, after the fixed-support comparison. -/
theorem minimum_slice {S : Finset E} {v : E} (hv : v ∈ S) (c : Bool) (L : Set ℕ)
    (g : ℝ → ℝ) (hg : Measurable g) (hn : ∀ t, 0 ≤ g t)
    {M : ℝ} (hb : ∀ t ∈ Set.Ioc (0:ℝ) 1, g t ≤ M)
    (f : Data E → ℝ) (hf : Measurable f) (hi : Integrable f (draw E n))
    (ub : ∀ w, f w ≤ gate c L g (w.coords v) *
      (Aux.offer w v S).event.indicator (1 : Data E → ℝ) w) :
    (∫ w, f w ∂draw E n) ≤ 1/2 * ((∫ t, g t * ((1-t)/2)^(S.card-1) ∂weightLaw) *
      (tagLaw n).real L) := by
  let μ := draw E n
  let G := fun t : ℝ => g t * ((1-t)/2)^(S.card-1)
  have mg : Measurable G := by unfold G; fun_prop
  rw [← gate_integral v c L mg]
  have mh := merge_meas {v}
  have eq : (μ.prod μ).map (merge {v}) = μ := splice_preserves _ _
  have ii : Integrable (f ∘ merge {v}) (μ.prod μ) := by
    apply (integrable_map_measure hf.aestronglyMeasurable mh.aemeasurable).mp
    rwa [eq]
  have h := integral_map (μ := μ.prod μ) mh.aemeasurable hf.aestronglyMeasurable
  rw [eq] at h
  change Integrable (fun z => f (merge {v} z)) (μ.prod μ) at ii
  rw [h,integral_prod _ ii]
  have mi : Measurable fun w : Data E => gate c L G (w.coords v) :=
    (gate_meas _ _ mg).comp ((measurable_pi_apply v).comp coords_meas)
  have ig : Integrable (fun w : Data E => gate c L G (w.coords v)) μ := by
    apply Integrable.of_bound mi.aestronglyMeasurable M
    filter_upwards [weight_ae (n := n) v] with x hx
    have hm := (hn _).trans (hb _ hx)
    have hG : 0 ≤ G (x.weight v) := mul_nonneg (hn _) (pow_nonneg (by linarith [hx.2]) _)
    have hle : G (x.weight v) ≤ M :=
      (mul_le_of_le_one_right (hn _) (pow_le_one₀ (by linarith [hx.2])
        (by linarith [hx.1.le]))).trans (hb _ hx)
    unfold gate
    simp only [Set.indicator,Pi.one_apply,Data.coords]
    by_cases h1 : x.color v ∈ ({c} : Set Bool) <;> by_cases h2 : x.tag v ∈ L <;>
      simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, norm_zero,
        Real.norm_of_nonneg hG] <;> assumption
  · apply integral_mono_ae ii.integral_prod_left ig
    filter_upwards [weight_ae (n := n) v,ii.prod_right_ae] with x hx hix
    let a := Aux.offer x v S
    let b := gate c L g (x.coords v)
    have nn : 0 ≤ b := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (mul_nonneg (hn _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have ig' := ((integrable_const (μ := μ) (1:ℝ)).indicator a.measurable).const_mul b
    refine (integral_mono hix ig' ?_).trans (le_of_eq ?_)
    · intro y
      let z := splice {v} x y
      have e : z.coords v = x.coords v := by simp [z,splice,Data.coords]
      have sub : z ∈ (Aux.offer z v S).event → y ∈ a.event := by
        intro hz t ht
        have ne : t ≠ v := (mem_erase.mp ht).1
        have u := hz t ht
        simpa [z,splice,ne,Aux.offer,a] using u
      refine (ub z).trans ?_
      rw [e]
      apply mul_le_mul_of_nonneg_left _ nn
      by_cases he : z ∈ (Aux.offer z v S).event
      · rw [Set.indicator_of_mem he,Set.indicator_of_mem (sub he)]
        exact le_rfl
      · rw [Set.indicator_of_notMem he]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [integral_const_mul]
      change b * (∫ y, a.event.indicator (1 : Data E → ℝ) y ∂draw E n) = _
      rw [integral_indicator_one a.measurable,
        Aux.event_price a hx.1.le hx.2]
      have hs : a.supp.card = S.card - 1 := card_erase_of_mem hv
      rw [hs]
      change b * ((1-x.weight v)/2)^(S.card-1) = _
      unfold b gate G
      dsimp only [Data.coords]
      ring


end
end Round2
