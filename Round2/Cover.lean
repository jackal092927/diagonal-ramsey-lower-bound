module

public import Round2.Fresh

@[expose] public section

open MeasureTheory Finset
namespace Round2
noncomputable section

variable {E A Ω : Type} [DecidableEq E] [Fintype E] [DecidableEq A] [MeasurableSpace Ω]
  {F : Events E A Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : Finset E → Set Ω} {s : Scale} {U W : Finset E} {B : Finset A}

/-- One term of the finite enumeration in (D). A term can be exceptional
(Q empty) or a marked tree. X is a fresh draw for the exposed coordinates,
Z the original draw for the remaining coordinates. -/
structure Term (E A Ω : Type) [MeasurableSpace Ω] where
  support : Finset E
  pivots : Finset E
  alternatives : Ω → Finset A
  nominal : Ω → E → ℝ
  localTest : Ω → Prop
  wins : Set (Ω × Ω)
  piece : Set Ω
  exposedLaw : Measure Ω
  shortfall : ℝ

def Term.localWeight (d : Term E A Ω) (s : Scale) :=
  {x | d.localTest x}.indicator (fun x => rebate s d.pivots (d.nominal x))

def Term.localIntegral (d : Term E A Ω) (s : Scale) :=
  ∫ x, d.localWeight s x ∂d.exposedLaw

/-- The split comparison is only a change to product coordinates. No winner
probability or other conditional avoidance bound is included here. -/
structure Sound (d : Term E A Ω) (F : Events E A Ω) (μ : Measure Ω) (G : Finset E → Set Ω)
    (s : Scale) (U W : Finset E) (B : Finset A) (q0 M T : ℝ) : Prop where
  inside : d.support ⊆ U
  size : (d.support.card : ℝ) ≤ M
  cost : ((d.support ∪ W).card : ℝ)*s.ell + d.pivots.card*d.shortfall ≤ T
  sep : ∀ a ∈ B, F.pivot a ∉ d.pivots
  finite : IsFiniteMeasure d.exposedLaw
  measurable : MeasurableSet d.wins
  integrable : Integrable (d.localWeight s) d.exposedLaw
  split : μ.real d.piece ≤ q0 * (d.exposedLaw.prod μ).real d.wins
  included : ∀ x z, (x,z) ∈ d.wins →
    d.localTest x ∧ z ∈ joint F G (U \ (d.support ∪ W))
      (retain F.supp (U \ (d.support ∪ W)) B ∪ d.alternatives x)
  enlarged : ∀ x, d.localTest x → F.valid (U \ (d.support ∪ W))
    (retain F.supp (U \ (d.support ∪ W)) B ∪ d.alternatives x)
  nominalMass : ∀ x, d.localTest x → ∀ v ∈ d.pivots,
    d.nominal x v - d.shortfall ≤ fiberMass F.pivot (q F μ) (d.alternatives x) v

variable {q0 M T : ℝ} {d : Term E A Ω}

theorem term_bound (law : Laws F μ s) (hs : Slack s) (small : BelowSize F μ G s U)
    (valid : F.valid U B) (hw : W ⊆ U) (hne : W.Nonempty) (hq : 0 ≤ q0)
    (h : Sound d F μ G s U W B q0 M T) :
    μ.real d.piece ≤ q0 * (goal F μ G s.alpha s.tau (U \ W) B *
      overhead s M T * d.localIntegral s) := by
  letI := h.finite
  refine h.split.trans (mul_le_mul_of_nonneg_left ?_ hq)
  refine fixed_support h.measurable d.localTest
    (fun x => joint F G (U \ (d.support ∪ W))
      (retain F.supp (U \ (d.support ∪ W)) B ∪ d.alternatives x)) _
    (fun x => rebate s d.pivots (d.nominal x)) h.included ?_ h.integrable
  intro x hx
  exact fresh_estimate law hs small valid hw hne h.inside h.sep (h.enlarged x hx)
    (d.nominal x) h.size h.cost (h.nominalMass x hx)

/-- The two combinatorial inputs are a covering by local terms,
and an upper bound on the *local* integrals (exception and shape sums). -/
structure Cover (F : Events E A Ω) (μ : Measure Ω) (G : Finset E → Set Ω)
    (s : Scale) (U W : Finset E) (B : Finset A) (q0 : ℝ) (bad : Set Ω) where
  n : ℕ
  terms : Fin n → Term E A Ω
  M : ℝ
  T : ℝ
  covers : bad ⊆ ⋃ i, (terms i).piece
  sound : ∀ i, Sound (terms i) F μ G s U W B q0 M T
  sum : overhead s M T * (∑ i, (terms i).localIntegral s) ≤ s.eps

theorem exposure_7 (law : Laws F μ s) (hs : Slack s)
    (small : BelowSize F μ G s U) (valid : F.valid U B)
    (hw : W ⊆ U) (hne : W.Nonempty) (hq : 0 ≤ q0)
    {bad : Set Ω} (c : Cover F μ G s U W B q0 bad) :
    μ.real bad ≤ q0 * (s.eps * goal F μ G s.alpha s.tau (U \ W) B) := by
  have h1 := (measureReal_mono (μ := μ) c.covers).trans (measureReal_iUnion_fintype_le _)
  have h2 := h1.trans (sum_le_sum (fun i _ => term_bound law hs small valid hw hne hq (c.sound i)))
  refine h2.trans ?_
  rw [← mul_sum, ← mul_sum, mul_assoc (goal _ _ _ _ _ _ _), mul_comm s.eps]
  apply mul_le_mul_of_nonneg_left _ hq
  exact mul_le_mul_of_nonneg_left c.sum (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)

theorem inputs_from_covers (law : Laws F μ s) (hs : Slack s)
    (empty : ∀ U, F.valid U ∅)
    (single : ∀ U, ∀ x ∈ U, Nonempty (Cover F μ G s U {x} ∅ 1 (G (U.erase x) \ G U)))
    (pinned : ∀ U a B, F.valid U (insert a B) → a ∉ B → (B.image F.pivot).card ≤ s.cap →
      Nonempty (Cover F μ G s U (F.supp a) B (q F μ a)
        (F.event a ∩ Failure F G U (F.supp a) B))) :
    ExposureInputs F μ G s := by
  constructor
  · intro U small x hx
    obtain ⟨c⟩ := single U x hx
    have h := exposure_7 law hs small (empty U) (singleton_subset_iff.mpr hx)
      (singleton_nonempty _) zero_le_one c
    simpa [goal, psi_empty _ _ hs.cutoff, Finset.sdiff_singleton_eq_erase] using h
  · intro U small a B valid hn hp
    obtain ⟨c⟩ := pinned U a B valid hn hp
    exact exposure_7 law hs small (law.subset valid (subset_insert _ _))
      (law.inside valid a (mem_insert_self _ _)) (law.nonempty valid a (mem_insert_self _ _)) (q_nonneg F μ a) c

end
end Round2
