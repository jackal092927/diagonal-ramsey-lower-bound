module

public import Round2.Graph
public import Round2.Discount
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace Round2
open Real Filter Topology
noncomputable section

def offset (x : ℝ) := log (2 * π) / 2 - 2 + log x

def threshold (x : ℝ) (k : ℕ) : ℝ :=
  (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
    ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x)

def normalized (k : ℕ) : ℝ :=
  exp 1 * (R k : ℝ) / (√2 * (2 : ℝ)^((k : ℝ)/2)) - k - log k / 2

/-- Propositions proved in Round2.Ramsey. -/
def Lower (x : ℝ) : Prop := ∀ᶠ k : ℕ in atTop, threshold x k < (R k : ℝ)
def FixedClaim : Prop := Lower (17/40)
def FamilyClaim : Prop := ∀ x : ℝ, 0 < x → x < xi → Lower x

/-- The extended codomain admits a sequence diverging to positive infinity. -/
def LimitClaim : Prop :=
  (offset xi : EReal) ≤ liminf (fun k : ℕ => (normalized k : EReal)) atTop

theorem threshold_iff (x : ℝ) (k : ℕ) :
    threshold x k < (R k : ℝ) ↔ offset x < normalized k := by
  unfold threshold normalized offset
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  have he : 0 < exp 1 := exp_pos _
  rw [← mul_lt_mul_iff_right₀ he]
  field_simp
  ring_nf

theorem threshold_nonneg (x : ℝ) : ∀ᶠ k : ℕ in atTop, 0 ≤ threshold x k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-offset x)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with k hk h1
  have hm : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast h1)
  unfold offset at hN
  unfold threshold
  exact mul_nonneg (by positivity) (by linarith)

theorem lower_iff_colorings (x : ℝ) :
    Lower x ↔ ∀ᶠ k : ℕ in atTop,
      ∃ G : SimpleGraph (Fin ⌊threshold x k⌋₊),
        (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X) := by
  constructor
  · intro h
    filter_upwards [h, threshold_nonneg x] with k hk hn
    exact (floor_bridge hn).mpr hk
  · intro h
    unfold Lower
    filter_upwards [h, threshold_nonneg x] with k hk hn
    exact (floor_bridge hn).mp hk

/-- Take liminf before approaching xi. No eventual endpoint assertion. -/
theorem family_to_limit (h : FamilyClaim) : LimitClaim := by
  have hp := xi_spec.1.1
  have hc : ContinuousAt offset xi := by
    unfold offset
    fun_prop (disch := exact hp.ne')
  have ht : Tendsto (fun x => (offset x : EReal)) (𝓝[<] xi) (𝓝 (offset xi : EReal)) :=
    EReal.tendsto_coe.mpr (hc.tendsto.mono_left nhdsWithin_le_nhds)
  unfold LimitClaim
  apply le_of_tendsto ht
  have he : ∀ᶠ x in 𝓝[<] xi, 0 < x :=
    (eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin] with x hx hx'
  apply le_liminf_of_le (by isBoundedDefault)
  have h' := h x hx hx'
  filter_upwards [h'] with k hk
  exact EReal.coe_le_coe_iff.mpr ((threshold_iff x k).mp hk).le

end
end Round2
