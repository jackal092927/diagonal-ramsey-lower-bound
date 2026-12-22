module

public import Round2.StepSum
public import Round2.PolyLog

@[expose] public section

namespace Round2.Standard
open Filter Real Params
noncomputable section
variable {m k t : ℕ}

theorem cap_exp (hm : 1 ≤ (m:ℝ)) (t : ℕ) :
    1 + stepCap m t ≤ exp (7 + 102*log m + 3*t) := by
  let D := ((t:ℝ)+1)*m
  have mp := zero_lt_one.trans_le hm
  have one : 1 ≤ (t:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le one hm
  have ha : 1 ≤ (m:ℝ)^100 * (2:ℝ)^t :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ (by norm_num))
  have a : D+D^2+1 ≤ 3*D^2 := by nlinarith
  have b : 1 ≤ (m:ℝ)^100 * (2:ℝ)^t * D^2 :=
    one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hd)
  have c : (2:ℝ)^t ≤ exp (t:ℝ) := by
    have le : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) le t
  have d : D ≤ exp t * m := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) mp.le
  have e : 7 ≤ exp 7 := by linarith [Real.add_one_le_exp 7]
  calc
    _ ≤ 7*((m:ℝ)^100*2^t)*D^2 := by
      change 1 + (m:ℝ)^100 * 2^t * 2 * (D+D^2+1) ≤ _
      nlinarith only [b,mul_le_mul_of_nonneg_left a (zero_le_one.trans ha)]
    _ ≤ exp 7 * ((m:ℝ)^100*exp t) * (exp t * m)^2 := by
      exact mul_le_mul (mul_le_mul e (mul_le_mul_of_nonneg_left c (by positivity))
        (by positivity) (exp_pos _).le) (pow_le_pow_left₀ (zero_le_one.trans hd) d 2)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show 7 + 102*log m + 3*(t:ℝ) = 7 + (100*log m + t) + 2*(t+log m) by ring,
        exp_add,exp_add,exp_add,show exp (100*log m) = (m:ℝ)^100 by
          simpa using Real.exp_nat_mul (log m) 100 |>.trans (congrArg (· ^ (100:ℕ)) (exp_log mp)),
        show exp (2*((t:ℝ)+log m)) = (exp t*m)^2 by
          rw [two_mul,exp_add,exp_add,exp_log mp,sq]]

theorem cap_polynomial (hk : 3 ≤ k) (hl : 1 ≤ log k)
    {C : ℝ} (hc : 1 ≤ C) (ht : (t:ℝ) ≤ C*(log k)^3) :
    (1+stepCap (k.choose 2) t)^t * (k.choose 2 : ℝ)^299 * (k:ℝ)^8 ≤
      exp ((1000+214*C^2)*(log k)^6) := by
  let m := k.choose 2
  have kp : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hm : 1 ≤ (m:ℝ) := kp.trans (size_bounds hk).1
  have mp := zero_lt_one.trans_le hm
  have hi : log m ≤ 2*log k := by
    have a := log_le_log mp (size_bounds hk).2
    rw [log_pow,Nat.cast_ofNat] at a
    exact a
  have u1 := one_le_pow₀ (n := 3) hl
  have u2 : log k ≤ (log k)^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (3:ℕ))
  have u3 : log k ≤ (log k)^6 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (6:ℕ))
  have u4 := le_mul_of_one_le_left (zero_le_one.trans u1) hc
  have large : 7 + 102*log m + 3*t ≤ 214*(C*(log k)^3) := by linarith
  have zn : 0 ≤ 7 + 102*log m + 3*t := by
    linarith [Real.log_nonneg hm,Nat.cast_nonneg (α := ℝ) t]
  have bound := mul_le_mul ht large zn (zero_le_one.trans (u1.trans u4))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [stepCap_nn m t]) (cap_exp hm t) t)
    (show 0 ≤ (m:ℝ)^299 by positivity)) (show 0 ≤ (k:ℝ)^8 by positivity)).trans ?_
  have eq1 := Real.exp_nat_mul (log m) 299
  have eq2 := Real.exp_nat_mul (log k) 8
  rw [exp_log mp,Nat.cast_ofNat] at eq1
  rw [exp_log (zero_lt_one.trans_le kp),Nat.cast_ofNat] at eq2
  rw [← exp_nat_mul,← eq1,← eq2,← exp_add,← exp_add,exp_le_exp]
  nlinarith only [bound,u3,hi,hl]

theorem cap_tail (x : ℝ) (p : Rates) :
    ∀ᶠ k in atTop, let u := params x p k
      let t := u.tests.H+2*u.tests.M+2
      (1+stepCap u.s.m t)^t * (u.s.m:ℝ)^299 * (k:ℝ)^8 ≤ Edge.power k := by
  filter_upwards [polylog_power (1000+214*(countCoeff p.labels)^2) 6,
    eventually_ge_atTop 3,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with k a hk hl
  exact (cap_polynomial hk hl (countCoeff_ge _) (cube_bound p.labels hk hl)).trans a

end
end Round2.Standard
