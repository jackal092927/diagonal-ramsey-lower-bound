module

public import Round2.Growth

@[expose] public section

open Real Filter Topology
noncomputable section
namespace Round2
set_option maxHeartbeats 800000

theorem leading_log (x : ℝ) (k : ℕ) (hk : 2 ≤ k) (hb : 0 ≤ shift x k) :
    log (leading x k) = log x + log (1 - 1 / (k : ℝ)) + logError x k -
      (log (Stirling.stirlingSeq k) - log (√π)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have h0 : 0 < 1 - 1 / (k : ℝ) := sub_pos.mpr ((div_lt_iff₀ hk0).mpr (by linarith))
  have h1 : 0 < 1 + shift x k / k := by positivity
  have hb1 : 0 < k + shift x k := by positivity
  have hp : 0 < threshold x k := by rw [threshold_factor]; positivity
  have fact : ((k-2).factorial : ℝ) * ((k : ℝ) * ((k : ℝ)-1)) = k.factorial := by
    rw [← Nat.cast_descFactorial_two, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hk]
  have fl := congrArg log fact
  rw [log_mul (by positivity) (by positivity), log_mul hk0.ne' hk1.ne'] at fl
  have hsub : log ((k : ℝ) - 1) = log k + log (1 - 1 / (k : ℝ)) := by
    rw [← log_mul hk0.ne' h0.ne']
    congr 1
    field_simp
  have hadd : log (k + shift x k) = log k + log (1 + shift x k / k) := by
    rw [← log_mul hk0.ne' h1.ne']
    congr 1
    field_simp
  have logN : log (threshold x k) =
      log 2 / 2 - 1 + k * (log 2 / 2) + (log k + log (1 + shift x k / k)) := by
    rw [threshold_factor, log_mul (by positivity) hb1.ne', hadd,
      log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_pow, log_sqrt (by norm_num), log_exp]
  have logS : log (Stirling.stirlingSeq k) =
      log k.factorial - ((log 2 + log k)/2 + k * (log k - 1)) := by
    rw [Stirling.stirlingSeq, log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_sqrt (by positivity),
      log_mul (by norm_num) hk0.ne', log_pow, log_div hk0.ne' (by positivity), log_exp]
  have sh : shift x k = log k / 2 + (log 2 + log π)/2 - 2 + log x := by
    unfold shift offset
    rw [log_mul (by norm_num) pi_pos.ne']
    ring
  unfold leading logError
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, logN, log_mul (by positivity) (by positivity), log_pow, logS,
      log_sqrt pi_pos.le, Nat.cast_choose_two, Nat.cast_sub hk, Nat.cast_ofNat]
  linarith only [fl, hsub, sh]

theorem leading_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (leading x) atTop (𝓝 x) := by
  have hn : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hlog : Tendsto (fun k => log (leading x k)) atTop (𝓝 (log x)) := by
    have h := (((hn.log one_ne_zero).const_add (log x)).add (log_error_limit x)).sub
      (hs.sub_const (log (√π)))
    rw [log_one, add_zero, add_zero, sub_self, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2, shift_nonneg x] with k hk hshift
    exact (leading_log x k hk hshift).symm
  have hh := hlog.rexp
  rw [exp_log hx] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2, k_le_threshold x] with k hk hN
  have hp : 0 < threshold x k := lt_of_lt_of_le
    (Nat.cast_pos.mpr (show 0 < k by omega)) hN
  exact exp_log (show 0 < leading x k by unfold leading; positivity)

end Round2
