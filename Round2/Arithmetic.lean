module

public import Round2.Discount
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.NatFactorial

@[expose] public section

namespace Round2
open Real Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

/-! Uniform degree-seven polynomial bound, integrated once and twice.
These checks use kernel arithmetic and the actual exponential and integrals. -/
def upper (d : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ range 8, (-x)^i / ((i.factorial : ℝ) * (i+1 : ℝ)^d)) + 1/8000000

theorem exp_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    exp (-x) ≤ upper 0 x := by
  have h := exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; linarith)
    (show 0 < 8 by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  have h' := (abs_le.mp h).2
  have ht : x ^ 8 * ((↑(Nat.succ 8) : ℝ) / (↑(Nat.factorial 8) * ↑(8:ℕ))) ≤ 1/8000000 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 8) (by positivity)).trans ?_
    norm_num
  unfold upper
  simp only [pow_zero, mul_one]
  linarith only [h', ht]

theorem avg_upper (d : ℕ) (x : ℝ) :
    (∫ t : ℝ in 0..1, upper d (x*t)) = upper (d+1) x := by
  let g := fun (i : ℕ) (t : ℝ) => (-(x*t))^i / ((i.factorial : ℝ) * (i+1 : ℝ)^d)
  have hi : ∀ i ∈ range 8, IntervalIntegrable (g i) volume 0 1 :=
    fun i _ => (show Continuous (g i) by unfold g; fun_prop).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun t => ∑ i ∈ range 8, g i t) volume 0 1 :=
    (show Continuous (fun t => ∑ i ∈ range 8, g i t) by unfold g; fun_prop).intervalIntegrable _ _
  unfold upper
  rw [intervalIntegral.integral_add hic (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum hi, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : g i = fun t : ℝ => ((-x)^i / ((i.factorial : ℝ) * (i+1 : ℝ)^d)) * t^i := by
    ext t
    unfold g
    rw [← neg_mul, mul_pow]
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
    sub_zero, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem average_step {f : ℝ → ℝ} {d : ℕ} (hf : Continuous f)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → f x ≤ upper d x)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    (∫ t : ℝ in 0..1, f (x*t)) ≤ upper (d+1) x := by
  rw [← avg_upper]
  have hC : Continuous (fun t : ℝ => upper d (x*t)) := by unfold upper; fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hf.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (hC.intervalIntegrable _ _)
  intro t ht
  exact h _ (mul_nonneg h0 ht.1) ((mul_le_of_le_one_right h0 ht.2).trans h1)

theorem C_upper (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : C x ≤ upper 1 x := by
  simpa only [C, neg_mul] using average_step (f := fun y => exp (-y)) (d := 0)
    (by fun_prop) (fun _ => exp_upper) x h0 h1

theorem B_upper (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : B x ≤ upper 2 x :=
  average_step continuous_C C_upper x h0 h1

theorem exp_a : exp 0.845 ≤ 2.327978 := by
  refine (exp_bound' (x := 0.845) (by norm_num) (by norm_num) (show 0 < 10 by decide)).trans ?_
  norm_num [sum_range_succ]

theorem exp_av : exp (0.845 + 0.005) ≤ 2.339647 := by
  refine (exp_bound' (x := 0.845+0.005) (by norm_num) (by norm_num)
    (show 0 < 10 by decide)).trans ?_
  norm_num [sum_range_succ]

theorem exp_v : exp 0.005 ≤ 1.00501253 := by
  refine (exp_bound' (x := 0.005) (by norm_num) (by norm_num) (show 0 < 5 by decide)).trans ?_
  norm_num [sum_range_succ]

theorem slack_exp : exp (0.999 * 0.0001) ≤ 1.0001000 := by
  refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem fixed_discounts :
    0.00028 < 0.9035 - exp (0.999 * 0.0001) * B (0.999*(17/40)) ∧
    0.00059 < 0.8155 - exp (0.999 * 0.0001) * C (0.999*(17/40)) := by
  have hb : B (0.999*(17/40)) ≤ 0.903125 := by
    refine (B_upper _ (by norm_num) (by norm_num)).trans ?_
    norm_num [upper, sum_range_succ]
  have hc : C (0.999*(17/40)) ≤ 0.814821 := by
    refine (C_upper _ (by norm_num) (by norm_num)).trans ?_
    norm_num [upper, sum_range_succ]
  exact ⟨by linarith only [mul_le_mul slack_exp hb (B_pos _).le (by norm_num)],
    by linarith only [mul_le_mul slack_exp hc (C_pos _).le (by norm_num)]⟩

theorem fixed_rates :
    0.00055 < 0.845 - 0.4251*(0.9035 + 0.8155*(exp 0.845-1)) ∧
    0.000024 < 0.005 - 0.4251*(exp (0.845+0.005)/65536 + exp 0.845*(exp 0.005-1)) ∧
    0.0054 < 1 - 0.4251*exp (0.845+0.005) := by
  have hp : 0 ≤ exp 0.005 - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by norm_num))
  have h := mul_le_mul exp_a (sub_le_sub exp_v (le_refl (1 : ℝ))) hp (by norm_num)
  exact ⟨by linarith only [exp_a], by linarith only [exp_av, h], by linarith only [exp_av]⟩

end
end Round2
