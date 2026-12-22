module

public import Round2.Induction
public import Round2.Integration

@[expose] public section

open Finset Real MeasureTheory
noncomputable section
namespace Round2
variable {E A Ω : Type} [DecidableEq E] [Fintype E] [DecidableEq A]
  {p : A → E} {wt : A → ℝ} {τ : ℝ} {Q : Finset E} {B N : Finset A}

/-- The sum includes eligible pivots with an empty candidate list. -/
theorem psi_grow (hq : ∀ a, 0 ≤ wt a) (ht : 0 ≤ τ)
    (sep : ∀ a ∈ B, p a ∉ Q) (w : E → ℝ)
    (hm : ∀ v ∈ Q, w v ≤ fiberMass p wt N v) :
    psi p wt τ B + (∑ v ∈ Q, (w v - τ)) ≤ psi p wt τ (B ∪ N) := by
  have he : ∑ v ∈ Q, (w v - τ) = ∑ v : E, if v ∈ Q then w v - τ else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  unfold psi
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h : v ∈ Q
  · have h0 : B.filter (fun a => p a = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha', he'⟩ := mem_filter.mp ha
      exact sep a ha' (he'.symm ▸ h)
    have hf : fiberMass p wt B v = 0 := by unfold fiberMass; rw [h0, sum_empty]
    rw [if_pos h, hf, zero_sub, max_eq_right (neg_nonpos.mpr ht), zero_add]
    exact (sub_le_sub ((hm _ h).trans (fiberMass_mono p hq subset_union_right v)) le_rfl).trans
      (le_max_left _ _)
  · rw [if_neg h, add_zero]
    exact max_le_max (sub_le_sub (fiberMass_mono p hq subset_union_left v) le_rfl) le_rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : Finset E → Set Ω} {F : Events E A Ω} {s : Scale} {U S W : Finset E}

def rebate (s : Scale) (Q : Finset E) (w : E → ℝ) :=
  ∏ v ∈ Q, exp (s.alpha * s.tau - s.alpha * w v)

def overhead (s : Scale) (M T : ℝ) := exp (s.r*M + s.alpha*T)

def BelowSize (F : Events E A Ω) (μ : Measure Ω) (G : Finset E → Set Ω)
    (s : Scale) (U : Finset E) :=
  ∀ V ⊂ U, Delete μ G s.r V ∧ Bound F μ G s.alpha s.tau V

omit [IsProbabilityMeasure μ] in
/-- Review (B) before integration. The enlarged family is charged all at once
on the strict subset. M bounds |S|, T bounds the total removed mass including
the per-pivot shortfall. When Q is empty the same bound applies to exceptions. -/
theorem fresh_estimate (law : Laws F μ s) (hs : Slack s)
    (small : BelowSize F μ G s U) (valid : F.valid U B)
    (hw : W ⊆ U) (hn : W.Nonempty) (hS : S ⊆ U)
    (sep : ∀ a ∈ B, F.pivot a ∉ Q)
    (ok : F.valid (U \ (S ∪ W)) (retain F.supp (U \ (S ∪ W)) B ∪ N))
    (w : E → ℝ) {M T e : ℝ} (size : (S.card : ℝ) ≤ M)
    (cost : ((S ∪ W).card : ℝ) * s.ell + Q.card * e ≤ T)
    (hm : ∀ v ∈ Q, w v - e ≤ fiberMass F.pivot (q F μ) N v) :
    μ.real (joint F G (U \ (S ∪ W)) (retain F.supp (U \ (S ∪ W)) B ∪ N)) ≤
      goal F μ G s.alpha s.tau (U \ W) B * overhead s M T * rebate s Q w := by
  let V := U \ (S ∪ W)
  let D := retain F.supp V B
  have strict := sdiff_ssubset hw hn
  have hsub : V ⊆ U \ W := sdiff_subset_sdiff (Subset.refl U) subset_union_right
  have hv := Finset.ssubset_of_subset_of_ssubset hsub strict
  have old : D ⊆ B := filter_subset _ _
  have removed := restrict_mass F.supp (q_nonneg F μ) (law.inside valid)
    (I := S ∪ W) (fun v h => law.localMass valid v (union_subset hS hw h))
  have loss := psi_loss F.pivot (q_nonneg F μ) s.tau old
  have gain := psi_grow (B := D) (q_nonneg F μ) hs.cutoff (fun a ha => sep a (old ha))
    (fun v => w v - e) hm
  have gain' : psi F.pivot (q F μ) s.tau B + (∑ v ∈ Q, (w v - s.tau)) - T ≤
      psi F.pivot (q F μ) s.tau (D ∪ N) := by
    have eq : (∑ v ∈ Q, (w v - e - s.tau)) =
        (∑ v ∈ Q, (w v - s.tau)) - Q.card * e := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    rw [eq] at gain
    change mass (q F μ) B - mass (q F μ) D ≤ _ at removed
    linarith only [cost, gain, removed, loss]
  have down : ∀ X ⊆ U \ W, Delete μ G s.r X :=
    fun X h => (small X (Finset.ssubset_of_subset_of_ssubset h strict)).1
  have sub : S \ W ⊆ U \ W := sdiff_subset_sdiff hS (Subset.refl W)
  have hsz := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (sdiff_subset : S \ W ⊆ S))).trans size
  have del := delete_many down sub
  rw [show (U \ W) \ (S \ W) = V by ext x; simp only [V, mem_sdiff, mem_union]; tauto] at del
  have d : μ.real (G V) ≤ exp (s.r*M) * μ.real (G (U \ W)) :=
    del.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsz hs.price)) measureReal_nonneg)
  refine ((small V hv).2 _ ok).trans ?_
  unfold goal overhead rebate
  rw [← exp_sum]
  refine (mul_le_mul_of_nonneg_right d (exp_pos _).le).trans ?_
  rw [mul_comm (exp (s.r * M)), mul_assoc, mul_assoc (μ.real _ * _), mul_assoc,
    ← exp_add, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply exp_le_exp.mpr
  have ee : (∑ v ∈ Q, (s.alpha * s.tau - s.alpha * w v)) =
      -(s.alpha * ∑ v ∈ Q, (w v - s.tau)) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ee]
  change s.r*M + -s.alpha * psi F.pivot (q F μ) s.tau (D ∪ N) ≤ _
  linarith only [mul_le_mul_of_nonneg_left gain' hs.positive]

end Round2
