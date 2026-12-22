module

public import Round2.Reduction

@[expose] public section

namespace Round2.Standard
open Real Filter Topology Finset
open scoped Classical
noncomputable section

theorem support_bound {m H M w : ℕ} (hm : (8:ℝ) ≤ m) (hh : (H:ℝ) ≤ (m:ℝ)^4)
    (hM : M ≤ H) (hw : w ≤ m) :
    ((2 + (H + 2*M + 2)*m : ℕ) : ℝ) + w ≤ (m:ℝ)^6 := by
  have h1 : (1:ℝ) ≤ m := by linarith
  have h2 : (M:ℝ) ≤ (m:ℝ)^4 := (Nat.cast_le.mpr hM).trans hh
  have h3 : (H:ℝ) + 2*M + 2 ≤ 5*(m:ℝ)^4 := by linarith [one_le_pow₀ (n := 4) h1]
  have h4 : (m:ℝ) ≤ (m:ℝ)^5 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ (5:ℕ) by decide)
  push_cast
  linarith only [one_le_pow₀ (n := 5) h1, h4,Nat.cast_le (α := ℝ) |>.mpr hw,
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 5)]

theorem codegree_price {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (he : Edge.power k ^ 2 ≤ (n:ℝ)) (hl : Edge.loadAt n k ≤ 1) :
    ((n-3).choose (k-3) : ℝ) * Aux.price (k.choose 2) ≤ k / Edge.power k := by
  have hp := Edge.power_pos k
  have h1 : 1 ≤ Edge.power k := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : Edge.power k ≤ (n:ℝ) := (show Edge.power k ≤ Edge.power k ^ 2 by nlinarith).trans he
  have h3 := Edge.ratio (by decide : 2 ≤ 3) hk hn
  rw [show 3-2 = (1:ℕ) by decide,pow_one] at h3
  refine (mul_le_mul_of_nonneg_right h3
    (show 0 ≤ Aux.price (k.choose 2) by unfold Aux.price; positivity)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_of_le_one_left (by positivity) hl).trans (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) hp h2)

def extra (p : Rates) (k : ℕ) :=
  let m := k.choose 2
  2 / (m:ℝ)^34 + p.α * (3 / (m:ℝ)^3 + (k:ℝ)^21 / Edge.power k)

theorem extra_limit (p : Rates) : Tendsto (extra p) atTop (𝓝 0) := by
  have a : Tendsto (fun k : ℕ => 2 / (k.choose 2 : ℝ)^34) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 34 ≠ 0)).comp size_limit)
  have b : Tendsto (fun k : ℕ => 3 / (k.choose 2 : ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp size_limit)
  have h := a.add ((b.add (Edge.power_limit 21)).const_mul p.α)
  rw [add_zero,mul_zero,add_zero] at h
  exact h

theorem extra_bound {k : ℕ} {p : Rates} {S T H d : ℝ} (hk : 3 ≤ k)
    (ha : 0 ≤ p.α) (ht : T ≤ (k.choose 2 : ℝ)^6) (hs : S ≤ T)
    (ht0 : 0 ≤ T) (hh : H ≤ (k.choose 2 : ℝ)^4)
    (hd : d ≤ k / Edge.power k) (hd0 : 0 ≤ d) :
    2 * delta (k.choose 2) * S + p.α * (T * ell (k.choose 2) + H * (T*d)) ≤ extra p k := by
  let m := k.choose 2
  have hp := Edge.power_pos k
  have hm : 0 < (m:ℝ) := (Nat.cast_pos.mpr (by omega : 0 < k)).trans_le (size_bounds hk).1
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha)
  · refine (mul_le_mul_of_nonneg_left (hs.trans ht)
      (show 0 ≤ 2 * delta m by unfold delta; positivity)).trans ?_
    change 2 * (1/(m:ℝ)^40) * (m:ℝ)^6 ≤ 2 / (m:ℝ)^34
    field_simp
    exact le_rfl
  · refine (mul_le_mul_of_nonneg_right ht (show 0 ≤ ell m by unfold ell; positivity)).trans ?_
    change (m:ℝ)^6 * (3/(m:ℝ)^9) ≤ 3/(m:ℝ)^3
    field_simp
    exact le_rfl
  · calc
      _ ≤ (m:ℝ)^4 * ((m:ℝ)^6 * (k/Edge.power k)) :=
        mul_le_mul hh (mul_le_mul ht hd hd0 (by positivity)) (mul_nonneg ht0 hd0) (by positivity)
      _ ≤ ((k:ℝ)^2)^4 * (((k:ℝ)^2)^6 * (k/Edge.power k)) := by
        have he : (m:ℝ) ≤ (k:ℝ)^2 := (size_bounds hk).2
        gcongr
      _ = _ := by ring

/-- The uniform multiplicative overhead is eventually below two. The
polynomial envelope here is deliberately much coarser than the actual H. -/
theorem overhead_bound {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ W : Finset u.E, W.card ≤ u.s.m →
        overhead u.s (Aux.sizeCost u.tests u.s) (Aux.massCost u.tests u.s W u.d₂) < 2 := by
  have h := (extra_limit p).rexp
  rw [exp_zero] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (1:ℝ) < 2), eventually_ge_atTop 3,
    k_le_threshold x, Edge.envelope x, size_limit.eventually (eventually_ge_atTop 8),
    size_limit.eventually (eventually_ge_atTop (coeff p.labels)),
    (Edge.load_limit c.pos).eventually_lt_const ((cert_below c).trans xi_spec.1.2)]
    with k h0 hk hn he hm hc hl
  let u := params x p k
  let m := k.choose 2
  have h1 : (1:ℝ) < m := lt_of_lt_of_le (by norm_num : (1:ℝ) < 8) hm
  have hf : 1 ≤ u.tests.f := Nat.ceil_pos.mpr (mul_pos (by norm_num) (log_pos h1))
  have hM : u.tests.M ≤ u.tests.H :=
    (Nat.le_mul_of_pos_left _ hf).trans (Nat.le_add_left _ _)
  have hh : (u.tests.H : ℝ) ≤ (m:ℝ)^4 := by
    refine (nodes_bound p.labels h1.le).trans ?_
    rw [show 4 = (3:ℕ)+1 by rfl, pow_succ' (m:ℝ) 3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro _ W hw
  have ht : Aux.sizeCost u.tests u.s + W.card ≤ (m:ℝ)^6 :=
    support_bound hm hh hM hw
  have hd := codegree_price hk (Nat.le_floor hn) he.1 hl.le
  refine lt_of_le_of_lt (exp_le_exp.mpr ?_) h0
  unfold Aux.massCost
  dsimp only
  rw [mul_assoc (_ + _) (u.d₂ : ℝ)]
  exact extra_bound hk c.al.le ht (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (by unfold Aux.sizeCost; positivity) hh hd (by unfold Aux.price; positivity)

end
end Round2.Standard
