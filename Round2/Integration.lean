module

public import Round2.Exposure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory
namespace Round2
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Fixed exposed support. The selected event may depend on *both* arguments.
Only its sections are compared to joint avoidance at deterministic thresholds. -/
theorem fixed_support {S : Set (X × Z)} (hs : MeasurableSet S)
    (L : X → Prop) (fresh : X → Set Z) (C : ℝ) (d : X → ℝ)
    (inc : ∀ x z, (x,z) ∈ S → L x ∧ z ∈ fresh x)
    (budget : ∀ x, L x → ν.real (fresh x) ≤ C * d x)
    (hd : Integrable ({x | L x}.indicator d) μ) :
    (μ.prod ν).real S ≤ C * ∫ x, {x | L x}.indicator d x ∂μ := by
  have hi : Integrable (S.indicator (1 : X × Z → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi, ← integral_const_mul]
  apply integral_mono hi.integral_prod_left (hd.const_mul C)
  intro x
  have hm : MeasurableSet (Prod.mk x ⁻¹' S) := hs.preimage measurable_prodMk_left
  have he : (fun z => S.indicator (1 : X × Z → ℝ) (x,z)) =
      (Prod.mk x ⁻¹' S).indicator 1 := by
    ext z
    by_cases hz : (x,z) ∈ S
    · simp [Set.indicator, hz]
    · simp [Set.indicator, hz]
  change (∫ z, S.indicator (1 : X × Z → ℝ) (x,z) ∂ν) ≤ C * {x | L x}.indicator d x
  rw [he, integral_indicator_one hm]
  by_cases h : L x
  · rw [Set.indicator_of_mem (show x ∈ {x | L x} from h)]
    exact (measureReal_mono (fun z hz => (inc x z hz).2)).trans (budget x h)
  · have hem : Prod.mk x ⁻¹' S = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => h (inc x z hz).1
    rw [hem, measureReal_empty, Set.indicator_of_notMem (show x ∉ {x | L x} from h), mul_zero]

namespace Tree
variable {E : Type} [DecidableEq E] {t : Tree E} {mark : ℕ}
  {P : Test E} {U W : Finset E}

/-- (A) and Fubini give the integrated bound (B), with C the common factor and
d the pointwise discount. No independence between alternative events is used. -/
theorem integration_B (y : X → Data E) (z : Z → Data E) (R : Finset E → Data E → Prop)
    (res : ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ s, R B s → R A s)
    (loc : ∀ A, Local A (R A)) (eligible : E → Prop) (m : t.Marked mark W)
    {S : Set (X × Z)} (hs : MeasurableSet S)
    (sel : ∀ x u, (x,u) ∈ S →
      let w := splice (t.support ∪ W) (y x) (z u)
      R (U \ W) w ∧ t.Selected P w U W)
    (C : ℝ) (d : X → ℝ)
    (fresh : ∀ x, t.Occurs P (y x) U W →
      ν.real {u | R (U \ (t.support ∪ W)) (z u) ∧ t.Joint P U W mark eligible (y x) (z u)}
        ≤ C * d x)
    (hd : Integrable ({x | t.Occurs P (y x) U W}.indicator d) μ) :
    (μ.prod ν).real S ≤ C * ∫ x, {x | t.Occurs P (y x) U W}.indicator d x ∂μ := by
  refine fixed_support hs _ _ C d ?_ fresh hd
  intro x u h
  exact inclusion_A R res loc eligible m (sel x u h).1 (sel x u h).2

end Tree
end Round2
