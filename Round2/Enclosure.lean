module

public import Round2.Arithmetic

@[expose] public section

namespace Round2.Enclosure
open Finset Real MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

def poly (d : ℕ) (x δ : ℝ) : ℝ :=
  (∑ i ∈ range 16, (-x)^i / ((i.factorial : ℝ) * (i+1 : ℝ)^d)) + δ

def err : ℝ := 1/10^17

theorem avg_poly (d : ℕ) (x δ : ℝ) :
    (∫ t : ℝ in 0..1, poly d (x*t) δ) = poly (d+1) x δ := by
  let g := fun (i : ℕ) (t : ℝ) => (-(x*t))^i / ((i.factorial : ℝ) * (i+1 : ℝ)^d)
  have hi : ∀ i ∈ range 16, IntervalIntegrable (g i) volume 0 1 :=
    fun i _ => (show Continuous (g i) by unfold g; fun_prop).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun t => ∑ i ∈ range 16, g i t) volume 0 1 :=
    (show Continuous (fun t => ∑ i ∈ range 16, g i t) by unfold g; fun_prop).intervalIntegrable _ _
  unfold poly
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

def Bracket (f : ℝ → ℝ) (d : ℕ) :=
  ∀ x ∈ Set.Icc (0:ℝ) (1/2), poly d x (-err) ≤ f x ∧ f x ≤ poly d x err

theorem exp_bracket : Bracket (fun x => exp (-x)) 0 := by
  intro x hx
  have h := exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx.1]; linarith [hx.2])
    (show 0 < 16 by norm_num)
  rw [abs_neg,abs_of_nonneg hx.1] at h
  have t : x ^ 16 * ((↑(Nat.succ 16) : ℝ) / (↑(Nat.factorial 16) * ↑(16:ℕ))) ≤ err := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 16) (by positivity)).trans ?_
    norm_num [err]
  obtain ⟨a,b⟩ := abs_le.mp (h.trans t)
  unfold poly
  simp only [pow_zero,mul_one]
  constructor <;> linarith only [a,b]

theorem step {f : ℝ → ℝ} {d : ℕ} (hf : Continuous f) (h : Bracket f d) :
    Bracket (fun x => ∫ t : ℝ in 0..1, f (x*t)) (d+1) := by
  intro x hx
  have z (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : x*t ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hx.1 ht.1,(mul_le_of_le_one_right hx.1 ht.2).trans hx.2⟩
  have hi := (hf.comp (continuous_const (y := x) |>.mul continuous_id)).intervalIntegrable
    (μ := volume) 0 1
  have hp (δ) : IntervalIntegrable (fun t : ℝ => poly d (x*t) δ) volume 0 1 :=
    (show Continuous (fun t : ℝ => poly d (x*t) δ) by unfold poly; fun_prop).intervalIntegrable _ _
  rw [← avg_poly,← avg_poly]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one (hp _) hi fun t ht => (h _ (z t ht)).1,
    intervalIntegral.integral_mono_on zero_le_one hi (hp _) fun t ht => (h _ (z t ht)).2⟩

theorem bracket_C : Bracket C 1 := by
  intro x hx
  simpa only [C,neg_mul,zero_add] using step (by fun_prop) exp_bracket x hx

theorem bracket_B : Bracket B 2 := step continuous_C bracket_C

theorem log_lo : log 0.42661715923688 ≤ -0.851868250507500 := by
  rw [← Real.exp_le_exp,exp_log (by norm_num)]
  have h := exp_bound (x := -0.851868250507500) (by norm_num) (show 0 < 20 by decide)
  have h' := (abs_le.mp h).1
  norm_num [sum_range_succ] at h'
  linarith only [h']

theorem log_hi : -0.851868250507477 ≤ log 0.42661715923689 := by
  rw [← Real.exp_le_exp,exp_log (by norm_num)]
  have h := exp_bound (x := -0.851868250507477) (by norm_num) (show 0 < 20 by decide)
  have h' := (abs_le.mp h).2
  norm_num [sum_range_succ] at h'
  linarith only [h']

theorem left_sign : F 0.42661715923688 < 0 := by
  have h : (0.42661715923688:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  have a := (bracket_C _ h).2
  have b := (bracket_B _ h).2
  norm_num [poly,err,sum_range_succ] at a b
  unfold F
  linarith only [a,b,log_lo]

theorem right_sign : 0 < F 0.42661715923689 := by
  have h : (0.42661715923689:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  have a := (bracket_C _ h).1
  have b := (bracket_B _ h).1
  norm_num [poly,err,sum_range_succ] at a b
  unfold F
  linarith only [a,b,log_hi]

theorem xi_interval : 0.42661715923688 < xi ∧ xi < 0.42661715923689 := by
  constructor
  · by_contra! le
    have a := F_increasing.monotoneOn ⟨xi_spec.1.1,xi_spec.1.2.le⟩ (by norm_num) le
    rw [xi_spec.2] at a
    exact left_sign.not_ge a
  · by_contra! le
    have a := F_increasing.monotoneOn (by norm_num) ⟨xi_spec.1.1,xi_spec.1.2.le⟩ le
    rw [xi_spec.2] at a
    exact right_sign.not_ge a

/-- The numerical gain displayed in (14), with outward rounding. -/
theorem gain_interval : 0.14813174949 < 1 + log xi ∧ 1 + log xi < 0.14813174950 := by
  have a : exp (-0.85186825051) < 0.42661715923688 := by
    have h := (abs_le.mp (exp_bound (x := -0.85186825051)
      (by norm_num) (show 0 < 20 by decide))).2
    norm_num [sum_range_succ] at h
    linarith only [h]
  have b : 0.42661715923689 < exp (-0.85186825050) := by
    have h := (abs_le.mp (exp_bound (x := -0.85186825050)
      (by norm_num) (show 0 < 20 by decide))).1
    norm_num [sum_range_succ] at h
    linarith only [h]
  have l := a.trans xi_interval.1
  have u := xi_interval.2.trans b
  rw [← Real.exp_log xi_spec.1.1,Real.exp_lt_exp] at l u
  constructor <;> linarith only [l,u]

end
end Round2.Enclosure
