module

public import Round2.Decay

@[expose] public section

namespace Round2.Edge
open Real Filter
noncomputable section
variable {k j n : ℕ}

theorem small_options (hj : 3 ≤ j) (h : 2*j ≤ k) (hk : k ≤ n)
    (hn : power k ^ 2 ≤ (n:ℝ)) (hl : loadAt n k ≤ 1) :
    (k:ℝ)^j * (n-k).choose (k-j) * (2^(j.choose 2) * Aux.price (k.choose 2)) ≤ 2*(k:ℝ)^2 * small k ^ (j-2) := by
  have hp := power_pos k
  have hk1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hh : j ≤ k := by omega
  have hc : ((n-k).choose (k-j) : ℝ) ≤ (n-2).choose (k-2) * ((k:ℝ)/n)^(j-2) :=
    (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_left hh n))).trans
      (ratio (by omega) hh hk)
  have ha : (k:ℝ)^j ≤ (k:ℝ)^2 * (k:ℝ)^(j-2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ j)]
  have cost : (k:ℝ) * (k/n) * (2 * power k) ≤ small k := by
    have hn0 : 0 < (n:ℝ) := (sq_pos_of_pos hp).trans_le hn
    rw [small]
    field_simp
    nlinarith only [hn, mul_le_mul_of_nonneg_right hk1 hn0.le]
  have p0 : 0 ≤ Aux.price (k.choose 2) := by unfold Aux.price; positivity
  calc
    _ ≤ ((k:ℝ)^2 * (k:ℝ)^(j-2) * ((n-2).choose (k-2) * ((k:ℝ)/n)^(j-2))) *
        (2 * (2 * power k)^(j-2) * Aux.price (k.choose 2)) :=
      mul_le_mul (mul_le_mul ha hc (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right (small_power hj h) p0) (by positivity) (by positivity)
    _ = 2*(k:ℝ)^2 * (loadAt n k * ((k:ℝ) * (k/n) * (2 * power k))^(j-2)) := by
      rw [loadAt, mul_pow, mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul hl (pow_le_pow_left₀ (by positivity) cost _) (by positivity)
        zero_le_one).trans (one_mul _).le

theorem large_options (hj : 3 ≤ j) (h : k < 2*j) (hj' : j ≤ k)
    (hn : (n:ℝ) ≤ (k:ℝ)^2 * power k ^ 2) :
    (k:ℝ)^(k-j) * (n-k).choose (k-j) * (2^(j.choose 2) * Aux.price (k.choose 2)) ≤
      2 * small k ^ (k-j) := by
  have hp := power_pos k
  have hc : ((n-k).choose (k-j) : ℝ) ≤ (n:ℝ)^(k-j) := by
    exact_mod_cast (Nat.choose_le_pow (n-k) (k-j)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n k) (k-j))
  have cost : (k:ℝ) * n * (2 / power k ^ 3) ≤ small k := by
    rw [small]
    calc
      _ ≤ (k:ℝ) * (k^2 * power k ^ 2) * (2 / power k ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
      _ = _ := by field_simp
  calc
    _ = 2 * ((((k:ℝ)^(k-j)) * (n-k).choose (k-j)) *
        ((2:ℝ)^(j.choose 2) / (2:ℝ)^(k.choose 2))) := by
      rw [price_eq (by omega)]
      ring
    _ ≤ 2 * ((k:ℝ)^(k-j) * (n:ℝ)^(k-j) * (2 / power k ^ 3)^(k-j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul le_rfl hc (by positivity) (by positivity))
        (large_power hj' h) (by positivity) (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cost _) (by norm_num)

def squareCap (k : ℕ) := exp (2*(log k)^2)

theorem square_ge (k : ℕ) : 1 ≤ squareCap k := one_le_exp_iff.mpr (by positivity)

theorem square_price (hk : 0 < k) (b : ℕ) :
    (k:ℝ)^(2*b) / 2^(b^2) ≤ squareCap k := by
  have h2 : 1/2 ≤ log 2 := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at a
    linarith
  have a := exp_nat_mul (log k) (2*b)
  have d := exp_nat_mul (log 2) (b^2)
  rw [exp_log (Nat.cast_pos.mpr hk)] at a
  rw [exp_log (by norm_num)] at d
  rw [← a,← d,← exp_sub,squareCap,exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (b:ℝ)),
    sq_nonneg (2*log k - b)]

def optionTerm (n k j b : ℕ) : ℝ :=
  (((n-k).choose (k-j) * k.choose b * k.choose (j-b) : ℕ) : ℝ) *
    (2^(j.choose 2) * Aux.price (k.choose 2) / 2^(b^2))

/-- Both ranges of the old vertex count, allowing even a completely old clique. -/
theorem option_le (hj : 3 ≤ j) (le : j ≤ k) (hk : k ≤ n)
    (lo : power k ^ 2 ≤ (n:ℝ)) (hi : (n:ℝ) ≤ (k:ℝ)^2 * power k ^ 2)
    (hl : loadAt n k ≤ 1) (hs : small k ≤ 1) (b : ℕ) (hb : b ≤ j) :
    optionTerm n k j b ≤ 2*(k:ℝ)^2 * squareCap k := by
  have h1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have pn : 0 ≤ Aux.price (k.choose 2) := by unfold Aux.price; positivity
  have hp := power_pos k
  have sn : 0 ≤ small k := by unfold small; positivity
  have c : (k.choose b : ℝ) ≤ (k:ℝ)^b := by exact_mod_cast Nat.choose_le_pow k b
  unfold optionTerm
  rw [Nat.cast_mul,Nat.cast_mul]
  rcases le_or_gt (2*j) k with h | h
  · have d : (k.choose (j-b) : ℝ) ≤ (k:ℝ)^(j-b) := by
      exact_mod_cast Nat.choose_le_pow k (j-b)
    have e : (k.choose b : ℝ)*k.choose (j-b) ≤ (k:ℝ)^j := by
      refine (mul_le_mul c d (by positivity) (by positivity)).trans ?_
      rw [←pow_add,Nat.add_sub_of_le hb]
    rw [mul_assoc ((n-k).choose (k-j) : ℝ),mul_comm ((n-k).choose (k-j) : ℝ)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity))
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) (by positivity)
      (by positivity)).trans ((small_options hj h hk lo hl).trans ?_)
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ sn hs).trans (square_ge k)) (by positivity)
  · have d : (k.choose (j-b) : ℝ) ≤ (k:ℝ)^(k-j+b) := by
      rw [← Nat.choose_symm (by omega : j-b ≤ k),show k-(j-b)=k-j+b by omega]
      exact_mod_cast Nat.choose_le_pow k (k-j+b)
    have lim := large_options hj h le hi
    have a := (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k-j) sn hs)
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_one] at a
    have e := (lim.trans a).trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (n := 2) h1))
    refine le_trans ?_ (mul_le_mul e (square_price (by omega : 0 < k) b)
      (by positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity)) d
      (by positivity) (by positivity)) (by positivity)).trans ?_
    rw [pow_add,show 2*b=b+b by omega,pow_add]
    exact le_of_eq (by ring)

end
end Round2.Edge
