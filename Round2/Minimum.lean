module

public import Round2.Discount
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace Round2
open Real MeasureTheory intervalIntegral
noncomputable section

/-- The sharp pointwise power loss, including the endpoints. -/
theorem power_loss {y b : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    0 ≤ y - y^(1+b) ∧ y - y^(1+b) ≤ b / exp 1 := by
  have h := Real.rpow_le_rpow_of_exponent_ge' hy.1 hy.2 zero_le_one (le_add_of_nonneg_right hb)
  rw [rpow_one] at h
  refine ⟨sub_nonneg.mpr h,?_⟩
  rcases hy.1.eq_or_lt with h0 | hp
  · rw [← h0,Real.zero_rpow (by positivity : 1+b ≠ 0), sub_zero]
    positivity
  have h1 := add_one_le_exp (-1 - log y)
  rw [exp_sub, exp_log hp, exp_neg, ← one_div, div_div] at h1
  have a : -log y * y ≤ 1 / exp 1 := by
    rw [← le_div_iff₀ hp, div_div]
    linarith
  have t := add_one_le_exp (log y * b)
  rw [Real.rpow_add hp, rpow_one, rpow_def_of_pos hp b, div_eq_mul_one_div b]
  linarith only [mul_le_mul_of_nonneg_left t hp.le, mul_le_mul_of_nonneg_left a hb]

def averaged (u a : ℝ) := ∫ y in (0:ℝ)..1, exp (-u*y^a)

/-- Expected price for a specified minimum of r independent weights after
integrating out the r-1 larger weights. The substitution is y = (1-t)^r. -/
theorem minimum_integral (u : ℝ) {r m : ℕ} (hr : 0 < r) :
    (∫ t : ℝ in 0..1, (1-t)^(r-1) * exp (-u*(1-t)^(m-1))) =
      averaged u (((m-1:ℕ):ℝ)/r) / r := by
  let a := (((m-1:ℕ):ℝ)/r)
  let f := fun y : ℝ => exp (-u*y^a)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : Continuous f := by unfold f; fun_prop (disch := exact ha)
  have he := integral_comp_mul_deriv (a := 0) (b := 1) (f := fun x => x^r)
    (f' := fun x => (r:ℝ)*x^(r-1)) (fun x _ => hasDerivAt_pow r x)
    (by fun_prop) hc
  simp only [zero_pow hr.ne', one_pow,Function.comp_apply] at he
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => t^(r-1) * exp (-u*t^(m-1))) 1
  simp only [sub_zero,sub_self] at flip
  rw [flip, eq_div_iff hp.ne', ← intervalIntegral.integral_mul_const]
  change _ = ∫ y : ℝ in 0..1, f y
  rw [← he]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  have eq : (x^r)^a = x^(m-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1]
    unfold a
    rw [mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  dsimp [f]
  rw [eq]
  ring

theorem averaged_leaf {a u : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) :
    averaged u a ≤ C u := by
  apply integral_mono_on (μ := volume) zero_le_one
    ((show Continuous (fun y : ℝ => exp (-u*y^a)) by fun_prop (disch := exact ha)).intervalIntegrable _ _)
    ((show Continuous (fun y : ℝ => exp (-u*y)) by fun_prop).intervalIntegrable _ _)
  intro y hy
  have h := Real.rpow_le_rpow_of_exponent_ge' hy.1 hy.2 ha ha1
  rw [rpow_one] at h
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hu))

theorem averaged_internal {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    averaged u (1+b) ≤ C u + u * b / exp 1 := by
  have ha : 0 ≤ 1 + b := by positivity
  let a := fun y : ℝ => exp (-u*y^(1+b))
  let c := fun y : ℝ => exp (-u*y)
  have hi : Continuous a := by unfold a; fun_prop (disch := exact ha)
  have hc : Continuous c := by unfold c; fun_prop
  have h := integral_mono_on (μ := volume) zero_le_one
    ((hi.intervalIntegrable _ _).sub (hc.intervalIntegrable _ _))
    (g := fun _ => u*b / exp 1) (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at h
  rw [← sub_le_iff_le_add', averaged, C, ← integral_sub (hi.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  apply h
  intro y hy
  obtain ⟨hx,hb'⟩ := power_loss hy hb
  let t := u * (y-y^(1+b))
  have ht : 0 ≤ t := mul_nonneg hu hx
  have he : c y = a y * exp (-t) := by
    unfold a c t
    rw [← exp_add]; congr 1; ring
  have hm : a y ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Real.rpow_nonneg hy.1 _))
  calc
    _ = a y * (1 - exp (-t)) := by rw [he]; ring
    _ ≤ a y * t := mul_le_mul_of_nonneg_left (by linarith [one_sub_le_exp_neg t]) (exp_pos _).le
    _ ≤ t := mul_le_of_le_one_left ht hm
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb' hu

end
end Round2
