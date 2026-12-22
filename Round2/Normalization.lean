module

public import Round2.Stirling

@[expose] public section

open Real Filter Topology
noncomputable section
namespace Round2

/-- Direct comparison includes both rounding and sampling without replacement.
The n-k+1 endpoint of the falling factorial beats N-k, where n = floor N. -/
theorem floor_factorial {k : ℕ} {N : ℝ} (hk : 2 ≤ k) (hN : (k : ℝ) ≤ N) :
    (1 - (k : ℝ)^2 / N) * N^(k-2) ≤
      (((⌊N⌋₊ - 2).descFactorial (k-2)) : ℝ) ∧
    (((⌊N⌋₊ - 2).descFactorial (k-2)) : ℝ) ≤ N^(k-2) := by
  let n := ⌊N⌋₊
  have nk : k ≤ n := Nat.le_floor hN
  have hn : 2 ≤ n := hk.trans nk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h0 := hk0.trans_le hN
  have num : ((k:ℝ) / N) ≤ 1 := (div_le_one h0).mpr hN
  constructor
  · have hpow := one_add_mul_le_pow (a := -((k:ℝ)/N)) (by linarith) (k-2)
    have hl : 1 - (k : ℝ)^2 / N ≤ (1 + -((k : ℝ)/N))^(k-2) := by
      apply le_trans _ hpow
      have hm := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le k 2)) (div_nonneg hk0.le h0.le)
      rw [sq, mul_div_assoc]
      linarith
    refine (mul_le_mul_of_nonneg_right hl (pow_nonneg h0.le _)).trans ?_
    rw [← mul_pow, add_mul, neg_mul, div_mul_cancel₀ _ h0.ne', one_mul]
    have lower : N + -(k:ℝ) ≤ ((n - 2 + 1 - (k - 2) : ℕ) : ℝ) := by
      rw [show n - 2 + 1 - (k - 2) = n+1-k by omega,
        Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add, Nat.cast_one]
      have hw : N < (n:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    refine (pow_le_pow_left₀ (by linarith) lower _).trans ?_
    exact_mod_cast Nat.pow_sub_le_descFactorial (n-2) (k-2)
  · have h : ((n-2 : ℕ) : ℝ) ≤ N :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le h0.le)
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) h (k-2))
    exact_mod_cast Nat.descFactorial_le_pow (n-2) (k-2)

theorem intensity_bounds (x : ℝ) (k : ℕ) (hk : 2 ≤ k) (hN : (k:ℝ) ≤ threshold x k) :
    (1 - (k : ℝ)^2 / threshold x k) * leading x k ≤ intensity x k ∧
      intensity x k ≤ leading x k := by
  have h := floor_factorial hk hN
  let n := ⌊threshold x k⌋₊
  have he : intensity x k =
      2 * ((n-2).descFactorial (k-2) : ℝ) / ((2:ℝ)^(k.choose 2) * (k-2).factorial) := by
    unfold intensity n
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  rw [he, leading, ← mul_div_assoc, mul_left_comm]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (by norm_num)) (by positivity),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by norm_num)) (by positivity)⟩

/-- Step 9 at the actual floor, without an assumption on the side of convergence. -/
theorem intensity_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ =>
      2 * ((⌊threshold x k⌋₊ - 2).choose (k-2) : ℝ) / (2 : ℝ)^(k.choose 2))
      atTop (𝓝 x) := by
  have hi := leading_limit hx
  have hlow := ((threshold_ratio x).const_sub 1).mul hi
  rw [sub_zero, one_mul] at hlow
  have h := (eventually_ge_atTop 2).and (k_le_threshold x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hi
    (h.mono (fun k hk => (intensity_bounds x k hk.1 hk.2).1))
    (h.mono (fun k hk => (intensity_bounds x k hk.1 hk.2).2))

end Round2
