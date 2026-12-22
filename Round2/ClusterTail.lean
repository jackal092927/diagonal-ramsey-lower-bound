module

public import Round2.ShapeSum
public import Round2.ClusterGrowth
public import Round2.ManyTail

@[expose] public section

namespace Round2.Standard
open Filter Real
noncomputable section
variable {x : ℝ} {p : Rates}

theorem cluster_tail (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        u.clusterSum U W ≤ 1/(u.s.m:ℝ)^299 := by
  have hx := (cert_below c).trans xi_spec.1.2
  filter_upwards [numeric c,cap_tail x p,Edge.overlap_decay c.pos hx,
    (Edge.load_limit c.pos).eventually_lt_const hx,Edge.envelope x,k_le_threshold x,
    (Edge.power_limit 8).eventually_lt_const zero_lt_one,eventually_ge_atTop 4,
    size_limit.eventually (eventually_ge_atTop 1)] with k b a o q g hn r hk hm
  intro u U W B pin scenario
  let R := Edge.power k / (k:ℝ)^8
  have kp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have kpos : 0 < (k:ℝ) := by linarith
  have pp := Edge.power_pos k
  have h : 1 ≤ (u.s.m:ℝ) := hm
  have mp := zero_lt_one.trans_le h
  have h0 : 0 ≤ u.p :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h)) mp.le
  have t : (1+u.p)^u.s.m ≤ (u.s.m:ℝ)^100 := by
    have e := moment_growth h 1
    rw [Nat.cast_one, one_mul, one_mul] at e
    exact e
  have hr : 1 ≤ R := by
    rw [div_lt_iff₀ pp,one_mul] at r
    exact (one_le_div (by positivity)).mpr r.le
  have two : R * (u.d₂ * Aux.price u.s.m) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (codegree_price (by omega : 3 ≤ k)
      (Nat.le_floor hn) g.1 q.le) (zero_le_one.trans hr)).trans ?_
    have le : (k:ℝ) ≤ (k:ℝ)^8 := by
      simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ k) (by decide : 1 ≤ (8:ℕ))
    unfold R
    rw [div_mul_div_comm,mul_comm (Edge.power k),div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right le pp.le
  have mass : R * Edge.overlapBound u.n u.k u.s.m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left o (zero_le_one.trans hr)).trans ?_
    have le : 4*(k:ℝ)^6 ≤ (k:ℝ)^8 := by
      rw [show 8 = (2:ℕ)+6 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    unfold R
    rw [div_mul_div_comm,mul_comm (Edge.power k),div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right le pp.le
  have bound := Params.cluster_bound b scenario h0 t hr q.le two mass
  refine le_trans ((le_div_iff₀ (zero_lt_one.trans_le hr)).mpr bound) ?_
  dsimp only at a
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hr) (by positivity),one_mul]
  exact (le_div_iff₀ (by positivity)).mpr a

theorem exceptional_tail (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        u.exceptionSum U W pin ≤ 10/(u.s.m:ℝ)^299 + u.pairSum U W := by
  filter_upwards [numeric c,space x p,many_tail c,cluster_tail c,half_arity,
    size_limit.eventually (eventually_ge_atTop 1)] with k b room a d f h
  intro u U W B pin scenario
  have h0 : 0 ≤ u.p :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h)) (Nat.cast_nonneg _)
  have low : 2*u.f ≤ u.s.m := f
  refine (Params.exceptional_bound b room scenario h0 (show u.f ≤ u.s.m by omega)).trans ?_
  refine (add_le_add (add_le_add (a U W B pin scenario) le_rfl) (d U W B pin scenario)).trans ?_
  exact le_of_eq (by ring)

end
end Round2.Standard
