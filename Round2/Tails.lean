module

public import Round2.Attachment
public import Round2.Series

@[expose] public section

namespace Round2.Standard
open Real Filter Topology
noncomputable section

variable {x : ℝ} {p : Rates}

def rho (x : ℝ) (p : Rates) (k : ℕ) :=
  load x k * exp (2 / (k.choose 2 : ℝ)) / p.z

theorem rho_limit (x : ℝ) (p : Rates) (hx : 0 < x) :
    Tendsto (rho x p) atTop (𝓝 (x / p.z)) := by
  have h : Tendsto (fun k : ℕ => 2 / (k.choose 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_limit
  have a := ((Edge.load_limit hx).mul h.rexp).div_const p.z
  rw [exp_zero,mul_one] at a
  exact a

theorem log_price {m : ℕ} (hm : 0 < (m:ℝ)) :
    exp (-(50 * log m)) = 1 / (m:ℝ)^50 := by
  rw [exp_neg, ← one_div]
  have h := Real.exp_nat_mul (log m) 50
  rw [exp_log hm,Nat.cast_ofNat] at h
  rw [h]

theorem terminal_tail :
    ∀ᶠ k : ℕ in atTop, let m := k.choose 2
      (1-cutoff m)^(m-arity m) ≤ 1 / (m:ℝ)^50 := by
  filter_upwards [arity_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    cutoff_limit.eventually_lt_const zero_lt_one,
    size_limit.eventually (eventually_ge_atTop 1)] with k ha hc hm
  let m := k.choose 2
  have h0 := zero_lt_one.trans_le hm
  have h := (div_lt_iff₀ h0).mp ha
  have le : arity m ≤ m := Nat.cast_le (α := ℝ) |>.mp (by change (arity m:ℝ) ≤ m; linarith)
  have hc0 : 0 ≤ cutoff m := div_nonneg (mul_nonneg (by norm_num) (log_nonneg hm)) h0.le
  refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hc.le) (one_sub_le_exp_neg _) _) ?_
  rw [← exp_nat_mul, ← log_price h0,exp_le_exp,Nat.cast_sub le]
  have he : (m:ℝ)*cutoff m = 100*log m := mul_div_cancel₀ _ h0.ne'
  linarith only [he,mul_le_mul_of_nonneg_right h.le hc0]

theorem tag_tail (c : Cert x p) :
    ∀ᶠ k : ℕ in atTop, let m := k.choose 2
      0 < rho x p k ∧ rho x p k < 1 ∧
      rho x p k ^ (⌈(log m)^2⌉₊+1) ≤ 1 / (m:ℝ)^50 := by
  let r := (1 + x/p.z) / 2
  have hz := c.pos.trans c.radius
  have hr := div_pos c.pos hz
  have h1 := (div_lt_one hz).mpr c.radius
  have r1 : r < 1 := by unfold r; linarith
  have r2 : x/p.z < r := by unfold r; linarith
  have hn := neg_pos.mpr (Real.log_neg (hr.trans r2) r1)
  have h := rho_limit x p c.pos
  have ht := tendsto_log_atTop.comp size_limit
  filter_upwards [h.eventually_lt_const r2,h.eventually_const_lt hr,
    ht.eventually (eventually_ge_atTop (50 / (-log r))),
    size_limit.eventually (eventually_ge_atTop 1)] with k hu hl hlog hm
  let m := k.choose 2
  have hm0 := zero_lt_one.trans_le hm
  have a := (div_le_iff₀ hn).mp hlog
  have b := mul_le_mul_of_nonneg_right a (log_nonneg hm)
  have q : (log m)^2 ≤ ((⌈(log m)^2⌉₊+1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨hl,hu.trans r1,(pow_le_pow_left₀ hl.le hu.le _).trans ?_⟩
  rw [← log_price hm0, ← Real.exp_log (hr.trans r2), ← exp_nat_mul,exp_le_exp]
  change 50 * log m ≤ log m * -log r * log m at b
  linarith only [b,mul_le_mul_of_nonneg_right q hn.le]

/-- RHS of (D) inside the overhead, after using the review's m^-100
exception estimate. This is a scalar expression, with no claim on the sum. -/
def rhs (x : ℝ) (p : Rates) (k : ℕ) :=
  let m := k.choose 2
  1 / (m:ℝ)^100 + 3 * m * pathMax p *
    (1 / (m:ℝ)^50 + p.labels * rho x p k ^ (⌈(log m)^2⌉₊+1))

theorem rhs_small (c : Cert x p) :
    ∀ᶠ k : ℕ in atTop, 2 * rhs x p k ≤ delta (k.choose 2) := by
  let A := 1 + 3 * pathMax p * (1 + (p.labels:ℝ))
  have hm : 0 < pathMax p := div_pos (mul_pos (c.pos.trans c.radius) (exp_pos _))
    (sub_pos.mpr c.path)
  have h := (tendsto_pow_atTop (by decide : 9 ≠ 0)).comp size_limit
  filter_upwards [tag_tail c, h.eventually (eventually_ge_atTop (2*A)),
    size_limit.eventually (eventually_ge_atTop 1)] with k ht hb hk
  let m := k.choose 2
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hk
  have h1 : 1 / (m:ℝ)^100 ≤ (m:ℝ) / (m:ℝ)^50 :=
    div_le_div₀ hp.le hk (by positivity) (pow_le_pow_right₀ hk (by decide))
  change 2*A ≤ (m:ℝ)^9 at hb
  unfold rhs
  dsimp only
  calc
    _ ≤ 2 * ((m:ℝ)/(m:ℝ)^50 + 3*m*pathMax p *
        (1/(m:ℝ)^50 + p.labels * (1/(m:ℝ)^50))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2.2 (by positivity))) (by positivity)))
        (by norm_num)
    _ = 2*A / (m:ℝ)^49 := by unfold A; field_simp
    _ ≤ (m:ℝ)^9 / (m:ℝ)^49 := div_le_div_of_nonneg_right hb (by positivity)
    _ = delta m := by rw [delta]; field_simp

end
end Round2.Standard
