module

public import Round2.Decay
public import Round2.Finite
public import Round2.Rates

@[expose] public section

namespace Round2
open Real Filter Topology
noncomputable section

namespace Standard
def degreeMax (n m : ℕ) := ⌊(n:ℝ) / (m:ℝ)^10⌋₊
def countMax (n m : ℕ) := ⌊(n:ℝ)^2 / (m:ℝ)^13⌋₊
def cap (n m : ℕ) := ⌊(n:ℝ)^2 / (2 * (m:ℝ)^13)⌋₊
def cutoff (m : ℕ) := 100 * log m / m
def delta (m : ℕ) := 1 / (m:ℝ)^40
def ell (m : ℕ) := 3 / (m:ℝ)^9
def eta (n k m : ℕ) := 3 * m * ell m + Edge.overlapBound n k m

def scale (n k m : ℕ) (p : Rates) : Scale :=
  ⟨m,cap n m,ell m,eta n k m,p.τ,p.α,p.γ,delta m,delta m,2*delta m⟩

def params (x : ℝ) (p : Rates) (k : ℕ) : Params :=
  let n := ⌊threshold x k⌋₊
  let m := k.choose 2
  ⟨k,n,cutoff m,⌈1000 * log m⌉₊,⌈(log m)^2⌉₊,p.labels,degreeMax n m,
    countMax n m,scale n k m p⟩

variable {n k : ℕ}

theorem size_bounds (hk : 3 ≤ k) :
    (k:ℝ) ≤ k.choose 2 ∧ (k.choose 2 : ℝ) ≤ (k:ℝ)^2 := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_choose_two]
  constructor <;> nlinarith

theorem size_limit : Tendsto (fun k : ℕ => (k.choose 2 : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3] with k h using (size_bounds h).1

theorem local_bound (hk : 4 ≤ k) (hn : k ≤ n) (hl : Edge.loadAt n k ≤ 1) :
    (Edge.localBound n k (degreeMax n (k.choose 2)) (countMax n (k.choose 2)) : ℝ) *
      Aux.price (k.choose 2) ≤ ell (k.choose 2) := by
  let m := k.choose 2
  have hk1 : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hm : (k:ℝ) ≤ m := (size_bounds (by omega : 3 ≤ k)).1
  have hm1 := hk1.trans hm
  have hp := zero_lt_one.trans_le hm1
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have b (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ k) :
      ((n-j).choose (k-j) : ℝ) * Aux.price m ≤ ((k:ℝ)/n)^(j-2) := by
    refine (mul_le_mul_of_nonneg_right (Edge.ratio h2 hj hn)
      (show 0 ≤ Aux.price m by unfold Aux.price; positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hl
  have d : (degreeMax n m : ℝ) ≤ n / (m:ℝ)^10 := Nat.floor_le (by positivity)
  have l : (countMax n m : ℝ) ≤ (n:ℝ)^2 / (m:ℝ)^13 := Nat.floor_le (by positivity)
  rw [Edge.localBound, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    add_mul, mul_assoc (2 * (degreeMax n _ : ℝ)), mul_assoc (countMax n _ : ℝ)]
  calc
    _ ≤ 2 * ((n:ℝ) / (m:ℝ)^10) * ((k:ℝ)/n)^(3-2 : ℕ) +
        ((n:ℝ)^2 / (m:ℝ)^13) * ((k:ℝ)/n)^(4-2 : ℕ) := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num))
        (b 3 (by decide) (by omega)) (by unfold Aux.price; positivity) (by positivity))
        (mul_le_mul l (b 4 (by decide) hk) (by unfold Aux.price; positivity) (by positivity))
    _ = 2 * (k:ℝ) / (m:ℝ)^10 + (k:ℝ)^2 / (m:ℝ)^13 := by
      norm_num
      field_simp
    _ ≤ 2 * (m:ℝ) / (m:ℝ)^10 + (m:ℝ)^2 / (m:ℝ)^13 := by gcongr
    _ ≤ _ := by
      change _ ≤ 3 / (m:ℝ)^9
      field_simp
      nlinarith

theorem deletion {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ 1/2) : exp (-(2*d)) ≤ 1-d := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := add_one_le_exp (2*d)
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-d by linarith)]


theorem room (x : ℝ) : ∀ᶠ k : ℕ in atTop,
    4*(k.choose 2 : ℝ)^13 ≤ (⌊threshold x k⌋₊ : ℝ)^2 := by
  filter_upwards [Edge.envelope x, eventually_ge_atTop 3,
    (Edge.power_limit 26).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)]
    with k hn hk hq
  have hp := Edge.power_pos k
  have h1 := (div_lt_iff₀ hp).mp hq
  have h2 : 1 ≤ Edge.power k :=
    Real.one_le_rpow (by norm_num) (by positivity)
  calc
    _ ≤ 4*((k:ℝ)^2)^13 := by gcongr; exact (size_bounds hk).2
    _ ≤ Edge.power k := by rw [← pow_mul]; norm_num; linarith
    _ ≤ Edge.power k ^ 2 := by nlinarith
    _ ≤ _ := hn.1.trans (by nlinarith [hn.1, show 1 ≤ Edge.power k ^ 2 by nlinarith])

theorem pay {m : ℕ} {a : ℝ} (hm : 0 < (m:ℝ)) (ha : 0 < a) (hb : 4 ≤ a*(m:ℝ)^27)
    (hn : 4*(m:ℝ)^13 ≤ (n:ℝ)^2) :
    2 * delta m * (n.choose 2 : ℝ) ≤ a * (cap n m : ℝ) := by
  have hq : 2 ≤ (n:ℝ)^2 / (2*(m:ℝ)^13) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hr : (n:ℝ)^2 / (4*(m:ℝ)^13) ≤ (cap n m : ℝ) := by
    have h := Nat.lt_floor_add_one ((n:ℝ)^2 / (2*(m:ℝ)^13))
    have eq : (n:ℝ)^2 / (4*(m:ℝ)^13) = (n:ℝ)^2 / (2*(m:ℝ)^13) / 2 := by ring
    rw [eq, cap]
    linarith
  calc
    _ ≤ (n:ℝ)^2 / (m:ℝ)^40 := by
      rw [delta, Nat.cast_choose_two]
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ ≤ a * ((n:ℝ)^2 / (4*(m:ℝ)^13)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (n:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr ha.le

end Standard
end
end Round2
