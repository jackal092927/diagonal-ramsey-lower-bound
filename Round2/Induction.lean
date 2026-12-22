module

public import Round2.Subtraction

@[expose] public section

open MeasureTheory Finset Real
noncomputable section
namespace Round2

variable {E A Ω : Type} [DecidableEq E] [Fintype E] [DecidableEq A] [MeasurableSpace Ω]
  {F : Events E A Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Finset E → Set Ω} {s : Scale} {U : Finset E} {B : Finset A}

def trivialEvent (E Ω : Type) (_ : Finset E) : Set Ω := Set.univ

omit [DecidableEq A] [IsProbabilityMeasure μ] in
theorem empty_bound (h : 0 ≤ s.tau) :
    μ.real (joint F H U ∅) ≤ goal F μ H s.alpha s.tau U ∅ := by
  simp [goal, psi_empty _ _ h, joint]

/-- (6) needs no good-event exposure estimate. The induction is on the
number of events and includes every restriction to a smaller variable set. -/
theorem large_family (law : Laws F μ s) (hs : Slack s)
    (out : Outside F μ (trivialEvent E Ω)) (valid : F.valid U B) :
    μ.real (joint F (trivialEvent E Ω) U B) ≤ exp (-s.gamma * mass (q F μ) B) := by
  suffices μ.real (joint F (trivialEvent E Ω) U B) ≤
      goal F μ (trivialEvent E Ω) s.gamma 0 U B by
    simpa [goal, trivialEvent, psi_zero F.pivot (q_nonneg F μ)] using this
  induction B using Finset.strongInductionOn generalizing U with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · subst B
      simp [goal, joint, psi_empty _ _ (le_refl (0 : ℝ))]
    have hv := law.subset valid (erase_subset a B)
    have hv' : F.valid U (insert a (B.erase a)) := by rw [insert_erase ha]; exact valid
    rw [← insert_erase ha]
    refine insert_event law hs out le_rfl (hs.positive.trans hs.gap.le) le_rfl hs.first
      hv' (notMem_erase a B) ?_ ?_ (ih _ (erase_ssubset ha) hv) ?_
    · intro V _ x _
      simp [trivialEvent]
    · intro V _ D hd vd
      exact ih _ (Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset ha)) vd
    · simp [Expose, Failure, trivialEvent]

omit [Fintype E] in
/-- Telescoping the pointwise deletion losses gives the global lower bound,
even when the good probability is very small. -/
theorem lower_Z (base : H ∅ = Set.univ) (del : ∀ V ⊆ U, Delete μ H s.r V) :
    exp (-(s.r * U.card)) ≤ μ.real (H U) := by
  have h := delete_many del (Subset.refl U)
  rw [sdiff_self, Finset.bot_eq_empty, base, probReal_univ] at h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  simpa only [mul_comm] using h

/-- The cap is checked *before* growing the pivot family. -/
theorem cap_bound (law : Laws F μ s) (hs : Slack s)
    (out : Outside F μ (trivialEvent E Ω)) (base : H ∅ = Set.univ)
    (pay : s.r * (Fintype.card E : ℝ) ≤ (s.gamma - s.alpha) * (s.tau * s.cap))
    (del : ∀ V ⊆ U, Delete μ H s.r V) (valid : F.valid U B)
    (hc : s.cap < (B.image F.pivot).card)
    (hh : ∀ v ∈ B.image F.pivot, s.tau < fiberMass F.pivot (q F μ) B v) :
    μ.real (joint F H U B) ≤ goal F μ H s.alpha s.tau U B := by
  have heavy := heavy_mass hs.cutoff _ hc hh
  have h1 := mul_le_mul_of_nonneg_left heavy (sub_nonneg.mpr hs.gap.le)
  have h2 := mul_le_mul_of_nonneg_left (psi_le_mass F.pivot (q_nonneg F μ) hs.cutoff B)
    hs.positive
  have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ U)) hs.price
  have sub : joint F H U B ⊆ joint F (trivialEvent E Ω) U B :=
    fun _ hw => ⟨Set.mem_univ _, hw.2⟩
  refine (measureReal_mono sub).trans ((large_family law hs out valid).trans ?_)
  unfold goal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lower_Z base del) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith only [h1, h2, h3, pay]

/-- Precisely the two situations of (7). Both induction targets are made
available on strict subsets only. The pinned version uses joint probability,
not division by the event mass. -/
structure ExposureInputs (F : Events E A Ω) (μ : Measure Ω) (H : Finset E → Set Ω)
    (s : Scale) : Prop where
  singleton : ∀ U, (∀ V ⊂ U, Delete μ H s.r V ∧ Bound F μ H s.alpha s.tau V) →
    ∀ x ∈ U, μ.real (H (U.erase x) \ H U) ≤ s.eps * μ.real (H (U.erase x))
  pinned : ∀ U, (∀ V ⊂ U, Delete μ H s.r V ∧ Bound F μ H s.alpha s.tau V) →
    ∀ a B, F.valid U (insert a B) → a ∉ B → (B.image F.pivot).card ≤ s.cap →
    Expose F μ H s.alpha s.tau s.eps U a B

def Ratio (μ : Measure Ω) (H : Finset E → Set Ω) (δ : ℝ) (U : Finset E) : Prop :=
  ∀ x ∈ U, (1 - δ) * μ.real (H (U.erase x)) ≤ μ.real (H U)

/-- Nested induction for (3) and (4), with an independent large-family
argument. No lower bound on a joint avoidance probability is assumed. -/
theorem simultaneous (law : Laws F μ s) (hs : Slack s) (out : Outside F μ H)
    (free : Outside F μ (trivialEvent E Ω)) (base : H ∅ = Set.univ)
    (pay : s.r * (Fintype.card E : ℝ) ≤ (s.gamma - s.alpha) * (s.tau * s.cap))
    (exp7 : ExposureInputs F μ H s) (U : Finset E) :
    Ratio μ H s.delta U ∧ Delete μ H s.r U ∧ Bound F μ H s.alpha s.tau U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have small : ∀ V ⊂ U, Delete μ H s.r V ∧ Bound F μ H s.alpha s.tau V :=
      fun V h => (ih V h).2
    have ratio : Ratio μ H s.delta U := by
      intro x hx
      have fail := exp7.singleton U small x hx
      have cover : H (U.erase x) ⊆ (H (U.erase x) \ H U) ∪ H U := by
        intro w hw
        by_cases h : w ∈ H U
        · exact Or.inr h
        · exact Or.inl ⟨hw, h⟩
      have ub := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le _ _)
      have gap := mul_le_mul_of_nonneg_right hs.single
        (measureReal_nonneg (μ := μ) (s := H (U.erase x)))
      linarith only [fail, ub, gap]
    have del : Delete μ H s.r U := by
      intro x hx
      have h := (mul_le_mul_of_nonneg_right hs.deletion measureReal_nonneg).trans (ratio x hx)
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
      exact h
    have down : ∀ V ⊆ U, Delete μ H s.r V := by
      intro V hv
      by_cases e : V = U
      · exact e.symm ▸ del
      exact (small V (Finset.ssubset_iff_subset_ne.mpr ⟨hv, e⟩)).1
    refine ⟨ratio, del, ?_⟩
    intro B valid
    induction B using Finset.strongInductionOn with
    | _ B ib =>
      rcases B.eq_empty_or_nonempty with h | hne
      · subst B
        exact empty_bound hs.cutoff
      by_cases hh : ∀ v ∈ B.image F.pivot, s.tau < fiberMass F.pivot (q F μ) B v
      · by_cases hc : s.cap < (B.image F.pivot).card
        · exact cap_bound law hs free base pay down valid hc hh
        obtain ⟨a, ha⟩ := hne
        have hv := law.subset valid (erase_subset a B)
        have hv' : F.valid U (insert a (B.erase a)) := by rw [insert_erase ha]; exact valid
        have pc := (card_le_card (image_mono (f := F.pivot) (erase_subset a B))).trans
          (le_of_not_gt hc)
        rw [← insert_erase ha]
        exact insert_event law hs out hs.price hs.positive hs.epsilon hs.second
          hv' (notMem_erase _ _) down (fun V h D _ vd => (small V h).2 D vd)
          (ib _ (erase_ssubset ha) hv)
          (exp7.pinned U small _ _ hv' (notMem_erase _ _) pc)
      push Not at hh
      obtain ⟨v, hv, hl⟩ := hh
      obtain ⟨C, hc, hp⟩ := drop_light (q_nonneg F μ) hv hl
      have hC := ib C hc (law.subset valid hc.1)
      unfold goal at hC ⊢
      rw [hp] at hC
      exact (measureReal_mono (joint_mono out.hereditary (Subset.refl U) hc.1)).trans hC

theorem positive_good (law : Laws F μ s) (hs : Slack s) (out : Outside F μ H)
    (free : Outside F μ (trivialEvent E Ω)) (base : H ∅ = Set.univ)
    (pay : s.r * (Fintype.card E : ℝ) ≤ (s.gamma - s.alpha) * (s.tau * s.cap))
    (exp7 : ExposureInputs F μ H s) (U : Finset E) :
    0 < μ.real (H U) ∧ (H U).Nonempty := by
  have pos := lt_of_lt_of_le (exp_pos _) (lower_Z (s := s) (μ := μ) (U := U) base
    (fun V _ => (simultaneous law hs out free base pay exp7 V).2.1))
  refine ⟨pos, ?_⟩
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, measureReal_empty] at pos
  exact pos.false

end Round2
