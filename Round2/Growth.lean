module

public import Round2.Target
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open Real Filter Topology
noncomputable section
namespace Round2

def shift (x : ℝ) (k : ℕ) := log k / 2 + offset x

def logError (x : ℝ) (k : ℕ) :=
  ((k : ℝ)-2) * log (1 + shift x k / k) - shift x k

def leading (x : ℝ) (k : ℕ) :=
  2 * (threshold x k)^(k-2) / ((2 : ℝ)^(k.choose 2) * (k-2).factorial)

def intensity (x : ℝ) (k : ℕ) : ℝ :=
  2 * ((⌊threshold x k⌋₊ - 2).choose (k-2) : ℝ) / (2 : ℝ)^(k.choose 2)

theorem shift_nonneg (x : ℝ) : ∀ᶠ k : ℕ in atTop, 0 ≤ shift x k := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (-2 * offset x))] with k hk
  change -2 * offset x ≤ log (k : ℝ) at hk
  unfold shift
  linarith

theorem shift_small (x : ℝ) :
    Tendsto (fun k : ℕ => shift x k / √(k : ℝ)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).tendsto_div_nhds_zero.comp hn
  have h1 : Tendsto (fun k : ℕ => log k / √(k : ℝ)) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow, Function.comp_def] using hlog
  have h2 : Tendsto (fun k : ℕ => offset x / √(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hn)
  have h := (h1.div_const 2).add h2
  rw [zero_div, zero_add] at h
  exact h.congr (fun k => by unfold shift; ring)

theorem shift_ratio (x : ℝ) :
    Tendsto (fun k : ℕ => shift x k / k) atTop (𝓝 0) := by
  have h := (shift_small x).div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply h.congr
  intro k
  change _ / √(k : ℝ) = _
  rw [div_div, mul_self_sqrt (Nat.cast_nonneg k)]

theorem log_error_limit (x : ℝ) : Tendsto (logError x) atTop (𝓝 0) := by
  have hlo : Tendsto (fun k : ℕ => -(2 * (shift x k / k) + (shift x k / √(k : ℝ))^2))
      atTop (𝓝 0) := by
    simpa using (((shift_ratio x).const_mul 2).add ((shift_small x).pow 2)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [shift_nonneg x, eventually_ge_atTop 2] with k hs hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    let u := shift x k / k
    have hu : 0 ≤ u := div_nonneg hs hk0.le
    have hp : 0 < 1 + u := by positivity
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have hq : 1 - u + u^2 ≥ (1 + u)⁻¹ := by
      rw [ge_iff_le, inv_le_iff_one_le_mul₀ hp]
      nlinarith [pow_nonneg hu 3]
    have hl : u-u^2 ≤ log (1+u) := by linarith
    have eq : (shift x k / √(k : ℝ))^2 = (k : ℝ) * u^2 := by
      unfold u
      rw [div_pow, sq_sqrt (by positivity)]
      field_simp
    have eq' : (k : ℝ) * u = shift x k := mul_div_cancel₀ _ hk0.ne'
    change -(2*u + (shift x k / √(k : ℝ))^2) ≤ ((k : ℝ)-2)*log (1+u) - shift x k
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk2), eq', sq_nonneg u]
  · filter_upwards [shift_nonneg x, eventually_ge_atTop 2] with k hs hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hu := div_nonneg hs hk0.le
    have h := log_le_sub_one_of_pos (show 0 < 1 + shift x k / k by positivity)
    have he : (k : ℝ) * (shift x k / k) = shift x k := mul_div_cancel₀ _ hk0.ne'
    unfold logError
    linarith only [hu, he, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk2)]

theorem threshold_factor (x : ℝ) (k : ℕ) :
    threshold x k = √2 / exp 1 * (√2)^k * (k + shift x k) := by
  have h : (2 : ℝ)^((k : ℝ)/2) = (√2)^k := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  unfold threshold shift offset
  rw [h]
  ring

theorem threshold_ratio (x : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 / threshold x k) atTop (𝓝 0) := by
  let c := √2 / exp 1
  have hc : 0 < c := by unfold c; positivity
  have hb : 1 < √(2 : ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).div_const c
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [threshold_nonneg x] with k hk using div_nonneg (sq_nonneg _) hk
  · filter_upwards [shift_nonneg x, eventually_ge_atTop 1] with k hs hk
    have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [threshold_factor, pow_one]
    change (k : ℝ)^2 / (c * (√2)^k * (k + shift x k)) ≤ (k : ℝ) / (√2)^k / c
    field_simp
    linarith

theorem k_le_threshold (x : ℝ) : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ threshold x k := by
  filter_upwards [shift_nonneg x, eventually_ge_atTop 1,
    (threshold_ratio x).eventually_lt_const zero_lt_one] with k hs hk ht
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < threshold x k := by rw [threshold_factor]; positivity
  have h := (div_lt_iff₀ hpos).mp ht
  nlinarith

end Round2
