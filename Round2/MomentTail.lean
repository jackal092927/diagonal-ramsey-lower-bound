module

public import Round2.Numeric

@[expose] public section

namespace Round2.Standard
open Filter Real
noncomputable section
variable {m : ℕ} {p : Rates} {x : ℝ}

theorem moment_growth (hm : 1 ≤ (m:ℝ)) (d : ℕ) :
    (1+(d:ℝ)*cutoff m)^m ≤ (m:ℝ)^(d*100) := by
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have hp : 0 ≤ cutoff m :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm)) mp.le
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((d:ℝ)*cutoff m)) m).trans ?_
  have h := Real.exp_nat_mul (log m) (d*100)
  rw [exp_log mp,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [← exp_nat_mul,← h,cutoff]
  exact le_of_eq (congrArg exp (by field_simp))

theorem free_tail (hm : 1 ≤ (m:ℝ)) :
    (1+7*cutoff m)^m / 4^⌈1000*log m⌉₊ ≤ 1/(m:ℝ)^300 := by
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have h4 : exp 1 ≤ 4 := by
    have a : exp (1/2) ≤ 2 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le a).trans (by norm_num)
  have l : (1+7*cutoff m)^m ≤ (m:ℝ)^700 := by simpa using moment_growth hm 7
  have r : (m:ℝ)^1000 ≤ 4^⌈1000*log m⌉₊ := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h4 _)
    have h := Real.exp_nat_mul (log m) 1000
    rw [exp_log mp,Nat.cast_ofNat] at h
    rw [← h,← exp_nat_mul,mul_one,exp_le_exp]
    exact Nat.le_ceil _
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right l (by positivity)).trans (by rw [←pow_add]; exact r)

theorem overlap_tail (c : Cert x p) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, Edge.overlapBound ⌊threshold x k⌋₊ k (k.choose 2) ≤
      1/(k.choose 2 : ℝ)^d := by
  filter_upwards [Edge.overlap_decay c.pos ((cert_below c).trans xi_spec.1.2),
    (Edge.power_limit (6+2*d)).eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    eventually_ge_atTop 3,size_limit.eventually (eventually_gt_atTop 0)] with k h g hk hm
  refine h.trans ((le_div_iff₀ (pow_pos hm d)).mpr ?_)
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (size_bounds hk).2 d
  rw [← pow_mul] at h2
  have hp := Edge.power_pos k
  rw [pow_add,div_lt_div_iff₀ hp (by norm_num)] at g
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  nlinarith only [g,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (k:ℝ)^6 by positivity)]

end
end Round2.Standard
