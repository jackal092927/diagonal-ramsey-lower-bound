module

public import Round2.Law

@[expose] public section

open MeasureTheory Finset Real
noncomputable section
namespace Round2

variable {E A Ω : Type} [DecidableEq E] [Fintype E] [DecidableEq A] [MeasurableSpace Ω]
  {F : Events E A Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Finset E → Set Ω} {s : Scale} {U : Finset E} {B : Finset A} {a : A}
  {r α τ ε : ℝ}

def pairCost (F : Events E A Ω) (H : Finset E → Set Ω) (U : Finset E)
    (B : Finset A) (a b : A) : Set Ω :=
  let V := U \ (F.supp a ∪ F.supp b)
  (F.event a ∩ F.event b) ∩ joint F H V (retain F.supp V B)

omit [Fintype E] [DecidableEq A] [MeasurableSpace Ω] in
theorem missed (her : ∀ ⦃U V⦄, V ⊆ U → H U ⊆ H V)
    (inside : ∀ b ∈ B, F.supp b ⊆ U) :
    let V := U \ F.supp a
    F.event a ∩ joint F H V (retain F.supp V B) ⊆
      (joint F H U B ∩ F.event a) ∪ (F.event a ∩ Failure F H U (F.supp a) B) ∪
      ⋃ b ∈ touch F B (F.supp a), pairCost F H U B a b := by
  classical
  intro V w hw
  by_cases h : w ∈ H U
  · by_cases hb : ∀ b ∈ B, w ∉ F.event b
    · exact Or.inl (Or.inl ⟨⟨h, hb⟩, hw.1⟩)
    push Not at hb
    obtain ⟨b, hB, he⟩ := hb
    have ht : b ∈ touch F B (F.supp a) := mem_filter.mpr ⟨hB, fun hd =>
      hw.2.2 b (mem_filter.mpr ⟨hB, subset_sdiff.mpr ⟨inside b hB, hd⟩⟩) he⟩
    have sub : U \ (F.supp a ∪ F.supp b) ⊆ V :=
      sdiff_subset_sdiff (Subset.refl U) subset_union_left
    refine Or.inr (Set.mem_biUnion ht ⟨⟨hw.1, he⟩, ?_⟩)
    refine ⟨her sub hw.2.1, ?_⟩
    intro c hc
    obtain ⟨hcB, hcs⟩ := mem_filter.mp hc
    exact hw.2.2 c (mem_filter.mpr ⟨hcB, Subset.trans hcs sub⟩)
  · exact Or.inl (Or.inr ⟨hw.1, hw.2, h⟩)

omit [IsProbabilityMeasure μ] in
/-- The joint occurrence of a touching pair pays for avoidance only outside
their union. This uses at most 2m deletions, independently of induction depth. -/
theorem pair_sum (law : Laws F μ s) (hs : Slack s) (out : Outside F μ H)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (valid : F.valid U (insert a B)) (hn : a ∉ B)
    (del : ∀ V ⊆ U, Delete μ H r V)
    (small : ∀ V ⊂ U, ∀ D ⊆ B, F.valid V D →
      μ.real (joint F H V D) ≤ goal F μ H α τ V D) :
    μ.real (⋃ b ∈ touch F B (F.supp a), pairCost F H U B a b) ≤
      q F μ a * (exp ((r + α * s.ell) * (2 * s.m)) * s.eta * goal F μ H α τ U B) := by
  have hv := law.subset valid (subset_insert a B)
  let M := exp ((r + α * s.ell) * (2 * s.m)) * goal F μ H α τ U B
  have hM : 0 ≤ M := mul_nonneg (exp_pos _).le (mul_nonneg measureReal_nonneg (exp_pos _).le)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ touch F B (F.supp a), μ.real (F.event a ∩ F.event b) * M := by
      refine sum_le_sum fun b hb => ?_
      have si : F.supp a ∪ F.supp b ⊆ U := union_subset
        (law.inside valid a (mem_insert_self _ _)) (law.inside hv b (mem_filter.mp hb).1)
      have ne : (F.supp a ∪ F.supp b).Nonempty := (law.nonempty valid a (mem_insert_self _ _)).mono subset_union_left
      have hm : ((F.supp a ∪ F.supp b).card : ℝ) ≤ 2 * s.m := by
        have hc := (card_union_le (F.supp a) (F.supp b)).trans
          (Nat.add_le_add (law.size valid a (mem_insert_self _ _)) (law.size hv b (mem_filter.mp hb).1))
        rw [two_mul]
        exact_mod_cast hc
      unfold pairCost
      dsimp only
      rw [out.two _ _ _ _ (law.restrict sdiff_subset hv) disjoint_sdiff]
      exact mul_le_mul_of_nonneg_left
        (restrict_bound law hs hr ha hv del small si ne hm) measureReal_nonneg
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (law.overlap valid hn) hM).trans ?_
      unfold M
      exact le_of_eq (by ring)

theorem pay_step {p L b j d q e M : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hM : 0 ≤ M) (hi : b ≤ M) (hl : q * b ≤ L)
    (hc : L ≤ j + d) (hd : d ≤ q * (e * M))
    (hp : p + j = b) (he : e ≤ 1 - α) :
    p ≤ M * exp (-α * q) := by
  have bound := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hq1)
  have err := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hM) hq
  calc
    _ ≤ M * (1 - α * q) := by linarith only [hl, hc, hd, hp, bound, err]
    _ ≤ _ := by
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) hM

/-- One common insertion proof for (6) and (4). The probability q multiplies
the whole error, even for an extremely rare inserted event. -/
theorem insert_event (law : Laws F μ s) (hs : Slack s) (out : Outside F μ H)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (gap : error s r α ε ≤ 1 - α) (valid : F.valid U (insert a B)) (hn : a ∉ B)
    (del : ∀ V ⊆ U, Delete μ H r V)
    (small : ∀ V ⊂ U, ∀ D ⊆ B, F.valid V D →
      μ.real (joint F H V D) ≤ goal F μ H α τ V D)
    (prev : μ.real (joint F H U B) ≤ goal F μ H α τ U B)
    (expose : Expose F μ H α τ ε U a B) :
    μ.real (joint F H U (insert a B)) ≤ goal F μ H α τ U (insert a B) := by
  have hv := law.subset valid (subset_insert a B)
  have hi := law.inside valid a (mem_insert_self a B)
  let V := U \ F.supp a
  let D := retain F.supp V B
  let M := goal F μ H α τ U B
  have qm := q_nonneg F μ a
  have low : q F μ a * μ.real (joint F H U B) ≤ μ.real (F.event a ∩ joint F H V D) := by
    rw [out.one _ _ _ (law.restrict sdiff_subset hv) disjoint_sdiff]
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (joint_mono out.hereditary sdiff_subset (filter_subset _ _))) qm
  have hfail : μ.real (F.event a ∩ Failure F H U (F.supp a) B) ≤
      q F μ a * (ε * (exp (r * s.m) * M)) :=
    expose.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (goal_delete del hi hr (Nat.cast_le.mpr (law.size valid a (mem_insert_self _ _)))) he) qm)
  have hpair := pair_sum law hs out hr ha valid hn del small
  have cover := (measureReal_mono (μ := μ) (missed (a := a) out.hereditary (law.inside hv))).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl hfail)) hpair))
  have split : joint F H U (insert a B) = joint F H U B \ F.event a := by
    ext w
    simp only [joint, Set.mem_setOf_eq, forall_mem_insert, Set.mem_diff]
    tauto
  have eq : μ.real (joint F H U (insert a B)) + μ.real (joint F H U B ∩ F.event a) =
      μ.real (joint F H U B) := by
    rw [split]
    exact measureReal_diff_add_inter (law.measurable a)
  have hM : 0 ≤ M := mul_nonneg measureReal_nonneg (exp_pos _).le
  have step : μ.real (joint F H U (insert a B)) ≤ M * exp (-α * q F μ a) := by
    refine pay_step qm measureReal_le_one hM prev low ?_ le_rfl eq gap
    unfold error
    exact cover.trans (le_of_eq (by unfold M; ring))
  have hp := psi_loss F.pivot (q_nonneg F μ) τ (subset_insert a B)
  unfold mass at hp
  rw [sum_insert hn] at hp
  refine step.trans ?_
  unfold M goal
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hp ha]

end Round2
