module

public import Round2.Hits
public import Round2.MomentTail

@[expose] public section

namespace Round2.Standard
open Filter Real
noncomputable section
variable {x : ℝ} {p : Rates}

theorem many_tail (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        u.manySum U W pin ≤ 9/(u.s.m:ℝ)^299 := by
  filter_upwards [numeric c,space x p,overlap_tail c 399,
    (Edge.load_limit c.pos).eventually_lt_const ((cert_below c).trans xi_spec.1.2),
    size_limit.eventually (eventually_ge_atTop 1)] with k b room o q hm
  intro u U W B pin scenario
  have h : 1 ≤ (u.s.m:ℝ) := hm
  have mp : 0 < (u.s.m:ℝ) := zero_lt_one.trans_le h
  have h0 : 0 ≤ u.p :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h)) mp.le
  refine (Params.many_bound b room scenario h0).trans ?_
  have qw : Edge.loadAt u.n u.k ≤ 1 := q.le
  have q0 : 0 ≤ Edge.loadAt u.n u.k := by unfold Edge.loadAt Aux.price; positivity
  have nneg : 0 ≤ (1+7*u.p)^u.s.m / 4^u.f := by positivity
  have t : (1+u.p)^u.s.m ≤ (u.s.m:ℝ)^100 := by
    have e := moment_growth h 1
    rw [Nat.cast_one, one_mul, one_mul] at e
    exact e
  have a : 8 * W.card * Edge.loadAt u.n u.k ≤ 8 * (u.s.m:ℝ) := by
    refine (mul_le_mul_of_nonneg_left qw (by positivity)).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.width b scenario)) (by norm_num)
  have r : Edge.overlapBound u.n u.k u.s.m ≤ 1 / (u.s.m:ℝ)^399 := o
  refine (add_le_add (mul_le_mul a (free_tail h) nneg (by positivity))
    (mul_le_mul t r (Edge.overlap_nn _ _ _) (by positivity))).trans ?_
  exact le_of_eq (by field_simp; ring)

end
end Round2.Standard
