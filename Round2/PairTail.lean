module

public import Round2.PairMass
public import Round2.ClusterTail

@[expose] public section

namespace Round2.Standard
open Filter Real
noncomputable section
variable {x : ℝ} {p : Rates} {k m : ℕ}

theorem twin_polynomial (hk : 1 ≤ (k:ℝ)) (hm : (m:ℝ) ≤ (k:ℝ)^2) :
    4*m + Edge.twinCap k ≤ 20 * (k:ℝ)^4 * Edge.squareCap k := by
  have t : (k:ℝ)+1 ≤ 2*k := by linarith
  have s := Edge.square_ge k
  have g : (k:ℝ)^2 ≤ (k:ℝ)^4 := pow_le_pow_right₀ hk (by decide)
  have le : (m:ℝ) ≤ (k:ℝ)^4 * Edge.squareCap k :=
    (hm.trans g).trans (le_mul_of_one_le_right (by positivity) s)
  have nn := zero_le_one.trans s
  have a : Edge.twinCap k ≤ 2*k*(2*k*(4*(k:ℝ)^2*Edge.squareCap k)) :=
    mul_le_mul t (mul_le_mul_of_nonneg_right t (by positivity)) (by positivity) (by positivity)
  linarith only [le,a]

theorem twin_absorb :
    ∀ᶠ k : ℕ in atTop,
      80*(k:ℝ)^1008 * Edge.squareCap k ≤ Edge.power k := by
  filter_upwards [polylog_power 1100 2,eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with k a hk l
  have h : 1 ≤ log k := l
  have e : 80 ≤ exp 80 := by linarith [add_one_le_exp 80]
  have t := exp_nat_mul (log k) 1008
  rw [exp_log (Nat.cast_pos.mpr hk),Nat.cast_ofNat] at t
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity))
    (zero_le_one.trans (Edge.square_ge k))) (le_trans ?_ a)
  rw [← t,Edge.squareCap,← exp_add,← exp_add,exp_le_exp]
  nlinarith

theorem pair_inputs (c : Cert x p) :
    ∀ᶠ k in atTop, (params x p k).PairInputs := by
  filter_upwards [Edge.envelope x,k_le_threshold x,
    (Edge.load_limit c.pos).eventually_lt_const ((cert_below c).trans xi_spec.1.2),
    Edge.small_limit.eventually_lt_const zero_lt_one] with k a b d e
  exact ⟨Nat.le_floor b,a.1,a.2,d.le,e.le⟩

theorem pair_tail (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        u.pairSum U W ≤ 1/(u.s.m:ℝ)^299 := by
  filter_upwards [numeric c,pair_inputs c,twin_absorb,
    Edge.overlap_decay c.pos ((cert_below c).trans xi_spec.1.2),eventually_ge_atTop 3,
    size_limit.eventually (eventually_ge_atTop 1)] with k b h a o hk hm
  intro u U W B pin scenario
  have kp : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by omega)
  have pp := Edge.power_pos k
  have m1 : 1 ≤ (u.s.m:ℝ) := hm
  have mp := zero_lt_one.trans_le m1
  have h0 : 0 ≤ u.p :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg m1)) mp.le
  have z : (1+u.p)^u.s.m ≤ (u.s.m:ℝ)^100 := by
    have e := moment_growth m1 1
    rw [Nat.cast_one, one_mul, one_mul] at e
    exact e
  have mm : (u.s.m:ℝ) ≤ (k:ℝ)^2 := (size_bounds hk).2
  have g := twin_polynomial kp mm
  have nn := zero_le_one.trans (Edge.square_ge k)
  have up := pow_le_pow_left₀ (by positivity) (z.trans (pow_le_pow_left₀ mp.le mm 100)) 2
  have tn := Edge.twin_nn k
  refine (Params.pair_bound b h scenario h0).trans ?_
  refine (mul_le_mul up (mul_le_mul g o (Edge.overlap_nn _ _ _) (by positivity))
    (mul_nonneg (add_nonneg (by positivity) tn) (Edge.overlap_nn _ _ _)) (by positivity)).trans ?_
  rw [le_div_iff₀ (pow_pos mp 299)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le mm 299) (by positivity)).trans ?_
  refine le_trans ?_ ((div_le_one pp).mpr a)
  exact le_of_eq (by ring)

theorem exception_bound (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        u.exceptionSum U W pin ≤ 11/(u.s.m:ℝ)^299 := by
  filter_upwards [exceptional_tail c,pair_tail c] with k h g
  intro u U W B pin scenario
  refine (h U W B pin scenario).trans ((add_le_add le_rfl (g U W B pin scenario)).trans ?_)
  exact le_of_eq (by ring)

end
end Round2.Standard
