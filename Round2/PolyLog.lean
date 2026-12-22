module

public import Round2.Overhead

@[expose] public section

namespace Round2.Standard
open Filter Real Topology
noncomputable section
variable {k m : ℕ}

theorem polylog_power (c : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, exp (c*(log k)^d) ≤ Edge.power k := by
  have h : Tendsto (fun k : ℕ => c * ((log k)^d / (k:ℝ))) atTop (𝓝 0) := by
    have a := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
    simpa [Function.comp_def] using a
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < log 2 / 4 from
    div_pos (log_pos (by norm_num)) (by norm_num)),eventually_ge_atTop 1] with k a hk
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [← mul_div_assoc,div_lt_iff₀ kp] at a
  rw [Edge.power,rpow_def_of_pos (by norm_num),exp_le_exp]
  linarith only [a]

def countCoeff (R : ℕ) : ℝ := 5 * (1 + 2001 * (1 + 5*R))

theorem countCoeff_ge (R : ℕ) : 1 ≤ countCoeff R := by
  unfold countCoeff
  linarith [Nat.cast_nonneg (α := ℝ) R]

theorem cube_bound (R : ℕ) (hk : 3 ≤ k) (hl : 1 ≤ log k) :
    let m := k.choose 2
    let M := 1 + R*(⌈(log m)^2⌉₊-1)
    ((nodes m R + 2*M + 2 : ℕ) : ℝ) ≤ countCoeff R * (log k)^3 := by
  intro m M
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have mp : 0 < (m:ℝ) := kp.trans_le (size_bounds hk).1
  have low := hl.trans (log_le_log kp (size_bounds hk).1)
  have hi : log m ≤ 2 * log k := by
    have a := log_le_log mp (size_bounds hk).2
    rw [log_pow,Nat.cast_ofNat] at a
    exact a
  have f0 : 1 ≤ ⌈1000 * log m⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have l0 : 0 ≤ log m := by linarith
  have small : (⌈1000 * log m⌉₊ : ℝ) ≤ 2001*log k := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 1000 * log m by positivity)]
  have sq : ((⌈(log m)^2⌉₊ - 1 : ℕ) : ℝ) ≤ 5 * (log k)^2 := by
    refine (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans ?_
    nlinarith only [Nat.ceil_lt_add_one (sq_nonneg (log m)),one_le_pow₀ (n := 2) hl,
      pow_le_pow_left₀ l0 hi 2]
  have Mle : (M:ℝ) ≤ (1+5*(R:ℝ))*(log k)^2 := by
    unfold M
    push_cast
    nlinarith only [one_le_pow₀ (n := 2) hl,
      mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) R)]
  have head : (nodes m R : ℝ) ≤ (1+2001*(1+5*(R:ℝ)))*(log k)^3 := by
    change ((1 + ⌈1000*log m⌉₊ * M : ℕ) : ℝ) ≤ _
    push_cast
    have pos : 0 ≤ 2001 * log k := by linarith
    nlinarith only [one_le_pow₀ (n := 3) hl,mul_le_mul small Mle (Nat.cast_nonneg _) pos]
  have more : M ≤ nodes m R :=
    (Nat.le_mul_of_pos_left _ f0).trans (Nat.le_add_left _ _)
  have le : 1 ≤ nodes m R := Nat.le_add_right _ _
  have size : nodes m R + 2*M + 2 ≤ 5 * nodes m R := by omega
  unfold countCoeff
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left head (by norm_num : (0:ℝ) ≤ 5))
  exact_mod_cast size

end
end Round2.Standard
