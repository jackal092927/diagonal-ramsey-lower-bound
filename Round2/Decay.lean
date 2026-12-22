module

public import Round2.Geometry
public import Round2.Normalization

@[expose] public section

open Real Filter Topology
namespace Round2.Edge
noncomputable section

def power (k : ℕ) := (2 : ℝ)^((k:ℝ)/4)
def small (k : ℕ) := 2*(k:ℝ)^3 / power k

theorem power_pos (k : ℕ) : 0 < power k := by unfold power; positivity

theorem power_limit (d : ℕ) : Tendsto (fun k : ℕ => (k:ℝ)^d / power k) atTop (𝓝 0) := by
  have hp := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) (show (0:ℝ) < 1/4 by norm_num)
  refine (tendsto_pow_const_div_const_pow_of_one_lt d hp).congr ?_
  intro k
  rw [power, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), one_div, inv_mul_eq_div]

theorem power_sq (k : ℕ) : power k ^ 2 = (√(2:ℝ))^k := by
  rw [power, sqrt_eq_rpow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

theorem small_limit : Tendsto small atTop (𝓝 0) := by
  unfold small; simpa [mul_div_assoc] using (power_limit 3).const_mul 2

variable {j k n : ℕ}

/-- Sampling prescribed vertices without replacement. -/
theorem ratio (h2 : 2 ≤ j) (hj : j ≤ k) (hk : k ≤ n) :
    ((n-j).choose (k-j) : ℝ) ≤ (n-2).choose (k-2) * ((k:ℝ)/n)^(j-2) := by
  induction j, h2 using Nat.le_induction with
  | base => simp
  | succ j h2 ih =>
    have h : j < k := hj
    have hn : j < n := h.trans_le hk
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnj : (0:ℝ) < n - (j:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    have he := Nat.add_one_mul_choose_eq (n-(j+1)) (k-(j+1))
    rw [show n-(j+1)+1 = n-j by omega,show k-(j+1)+1 = k-j by omega] at he
    have eq : ((n-(j+1)).choose (k-(j+1)) : ℝ) =
        (n-j).choose (k-j) * (((k:ℝ)-j)/(n-j)) := by
      rw [← mul_div_assoc, eq_div_iff hnj.ne', mul_comm]
      rw [← Nat.cast_sub hn.le, ← Nat.cast_sub h.le]
      exact_mod_cast he
    have div : ((k:ℝ)-j)/(n-j) ≤ (k:ℝ)/n := by
      rw [div_le_div_iff₀ hnj hn0]
      nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk)
        (Nat.cast_nonneg (α := ℝ) j)]
    rw [eq, show j+1-2 = j-2+1 by omega, pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left div (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (ih h.le) (by positivity))

theorem small_power (hj : 3 ≤ j) (h : 2*j ≤ k) :
    (2:ℝ)^(j.choose 2) ≤ 2 * (2 * power k)^(j-2) := by
  have he : 2 * power k = (2:ℝ)^((1:ℝ)+k/4) := by
    rw [rpow_add (by norm_num : (0:ℝ) < 2), rpow_one]; rfl
  rw [he, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) (j.choose 2)]
  -- Put the standalone factor 2 in the exponent.
  have hc : (2:ℝ)^((1:ℝ)+(1+(k:ℝ)/4)*↑(j-2)) =
      2 * (2:ℝ)^((1+(k:ℝ)/4)*↑(j-2)) := by
    rw [rpow_add (by norm_num : (0:ℝ) < 2), rpow_one]
  rw [←hc]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_choose_two, Nat.cast_sub (show 2 ≤ j by omega)]
  push_cast
  have a : (3:ℝ) ≤ j := by exact_mod_cast hj
  have b : 2*(j:ℝ) ≤ k := by exact_mod_cast h
  nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)-2 by linarith) (show 0 ≤ (k:ℝ)-2*j+2 by linarith)]

theorem large_power (hj : j ≤ k) (h : k < 2*j) :
    (2:ℝ)^(j.choose 2) / (2:ℝ)^(k.choose 2) ≤ (2 / power k ^ 3)^(k-j) := by
  have he : 2 / power k ^ 3 = (2:ℝ)^((1:ℝ) - (k:ℝ)/4*3) := by
    rw [power, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      rpow_sub (by norm_num : (0:ℝ) < 2), rpow_one, Nat.cast_ofNat]
  rw [he, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) (j.choose 2), ← Real.rpow_natCast (2:ℝ) (k.choose 2),
    ← rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hj]
  have a : (j:ℝ) ≤ k := by exact_mod_cast hj
  have b : (k:ℝ) < 2*j := by exact_mod_cast h
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 2*(j:ℝ)-k+2 by linarith)]

def loadAt (n k : ℕ) : ℝ := (n-2).choose (k-2) * Aux.price (k.choose 2)

theorem price_eq (hk : 2 ≤ k) : Aux.price (k.choose 2) = 2 / (2:ℝ)^(k.choose 2) := by
  have hlo := Nat.choose_le_choose 2 hk
  rw [Nat.choose_self] at hlo
  rw [Aux.price, div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← pow_succ', Nat.sub_add_cancel hlo]

theorem load_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => loadAt ⌊threshold x k⌋₊ k) atTop (𝓝 x) := by
  apply (intensity_limit hx).congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [loadAt, price_eq hk]
  ring

theorem envelope (x : ℝ) : ∀ᶠ k : ℕ in atTop,
    power k ^ 2 ≤ (⌊threshold x k⌋₊ : ℝ) ∧
    (⌊threshold x k⌋₊ : ℝ) ≤ (k:ℝ)^2 * power k ^ 2 := by
  let c := √2 / exp 1
  have hc : 0 < c := by unfold c; positivity
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [shift_nonneg x, hu.eventually (eventually_ge_atTop (2/c)),
    hu.eventually (eventually_ge_atTop (2*c)), (shift_ratio x).eventually_lt_const zero_lt_one,
    eventually_ge_atTop 2] with k h0 h1 h2 h3 hk
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hq := (div_lt_iff₀ hp).mp h3
  have he : threshold x k = c * power k ^ 2 * (k + shift x k) := by
    rw [power_sq, threshold_factor]
  have ht : 0 ≤ threshold x k := by rw [he]; positivity
  have hb : 1 ≤ power k ^ 2 := by
    rw [power_sq]
    exact one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  constructor
  · have hr : 2 ≤ (k:ℝ)*c := (div_le_iff₀ hc).mp h1
    have hl := Nat.lt_floor_add_one (threshold x k)
    rw [he] at hl ⊢
    nlinarith only [hl,hb,mul_le_mul_of_nonneg_right hr (sq_nonneg (power k)),
      mul_nonneg (mul_nonneg hc.le (sq_nonneg (power k))) h0]
  · refine (Nat.floor_le ht).trans ?_
    rw [he, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change 2*c ≤ (k:ℝ) at h2
    nlinarith only [mul_le_mul_of_nonneg_left hq.le hc.le,
      mul_le_mul_of_nonneg_right h2 hp.le]

def contribution (n k j : ℕ) : ℝ :=
  ((k.choose j * (n-k).choose (k-j) : ℕ) : ℝ) * ((2:ℝ)^(j.choose 2) * Aux.price (k.choose 2))

theorem small_case (hj : 3 ≤ j) (h : 2*j ≤ k) (hk : k ≤ n)
    (hn : power k ^ 2 ≤ (n:ℝ)) (hl : loadAt n k ≤ 1) :
    contribution n k j ≤ 2*(k:ℝ)^2 * small k ^ (j-2) := by
  have hp := power_pos k
  have hk1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hh : j ≤ k := by omega
  have hc : ((n-k).choose (k-j) : ℝ) ≤ (n-2).choose (k-2) * ((k:ℝ)/n)^(j-2) :=
    (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_left hh n))).trans
      (ratio (by omega) hh hk)
  have ha : (k.choose j : ℝ) ≤ (k:ℝ)^2 * (k:ℝ)^(j-2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ j)]
    exact_mod_cast Nat.choose_le_pow k j
  have cost : (k:ℝ) * (k/n) * (2 * power k) ≤ small k := by
    have hn0 : 0 < (n:ℝ) := (sq_pos_of_pos hp).trans_le hn
    rw [small]
    field_simp
    nlinarith only [hn, mul_le_mul_of_nonneg_right hk1 hn0.le]
  have p0 : 0 ≤ Aux.price (k.choose 2) := by unfold Aux.price; positivity
  unfold contribution
  rw [Nat.cast_mul]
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

theorem large_case (hj : 3 ≤ j) (h : k < 2*j) (hj' : j ≤ k)
    (hn : (n:ℝ) ≤ (k:ℝ)^2 * power k ^ 2) :
    contribution n k j ≤ 2 * small k ^ (k-j) := by
  have hp := power_pos k
  have ha : (k.choose j : ℝ) ≤ (k:ℝ)^(k-j) := by
    rw [← Nat.choose_symm hj']
    exact_mod_cast Nat.choose_le_pow k (k-j)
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
    _ = 2 * (((k.choose j : ℝ) * (n-k).choose (k-j)) *
        ((2:ℝ)^(j.choose 2) / (2:ℝ)^(k.choose 2))) := by
      rw [contribution, price_eq (by omega), Nat.cast_mul]
      ring
    _ ≤ 2 * ((k:ℝ)^(k-j) * (n:ℝ)^(k-j) * (2 / power k ^ 3)^(k-j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul ha hc (by positivity) (by positivity))
        (large_power hj' h) (by positivity) (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cost _) (by norm_num)

theorem overlap_nn (n k m : ℕ) : 0 ≤ overlapBound n k m := by
  unfold overlapBound Aux.price
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- Explicit exponential envelope for the two ranges in (1). -/
theorem overlap_decay {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∀ᶠ k : ℕ in atTop, overlapBound ⌊threshold x k⌋₊ k (k.choose 2) ≤
      4*(k:ℝ)^6 / power k := by
  filter_upwards [envelope x, (load_limit hx).eventually_lt_const hx1,
    k_le_threshold x, eventually_ge_atTop 4, small_limit.eventually_lt_const zero_lt_one]
    with k hn hl hN hk hs
  let n := ⌊threshold x k⌋₊
  have hk1 : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hv : 0 ≤ small k := div_nonneg (by positivity) (power_pos _).le
  have upper (j) (h : j ∈ Finset.Ico 3 k) :
      contribution n k j ≤ 2*(k:ℝ)^2 * small k := by
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp h
    have red (d : ℕ) (hd : 1 ≤ d) : small k ^ d ≤ small k := by
      simpa using pow_le_pow_of_le_one hv hs.le hd
    rcases le_or_gt (2*j) k with ht | ht
    · exact (small_case hj ht (Nat.le_floor hN) hn.1 hl.le).trans
        (mul_le_mul_of_nonneg_left (red _ (by omega)) (by positivity))
    · exact (large_case hj ht hj'.le hn.2).trans
        (mul_le_mul (by nlinarith) (red _ (by omega)) (by positivity) (by positivity))
  have ht := Finset.sum_le_card_nsmul (Finset.Ico 3 k) (contribution n k)
    (2*(k:ℝ)^2 * small k) upper
  rw [nsmul_eq_mul, Nat.card_Ico] at ht
  refine ht.trans ?_
  calc
    _ ≤ (k:ℝ) * (2*(k:ℝ)^2 * small k) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 3)) (by positivity)
    _ = _ := by unfold small; ring

theorem overlap_limit {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun k => overlapBound ⌊threshold x k⌋₊ k (k.choose 2)) atTop (𝓝 0) := by
  have h := (power_limit 6).const_mul 4
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => overlap_nn _ _ _) ?_
  filter_upwards [overlap_decay hx hx1] with k hk
  rwa [← mul_div_assoc]

end
end Round2.Edge
