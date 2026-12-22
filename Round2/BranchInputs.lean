module

public import Round2.BranchCaps

@[expose] public section

namespace Round2
open Finset Real Filter MeasureTheory intervalIntegral
open scoped Classical
noncomputable section

theorem averaged_nn (u a : ℝ) : 0 ≤ averaged u a :=
  integral_nonneg zero_le_one fun _ _ => (exp_pos _).le

theorem averaged_le_one {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) : averaged u a ≤ 1 := by
  have h := integral_mono_on (μ := volume) zero_le_one
    ((show Continuous (fun y : ℝ => exp (-u*y^a)) by fun_prop (disch := exact ha)).intervalIntegrable _ _)
    (g := fun _ => 1) (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at h
  exact h fun y hy => exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Real.rpow_nonneg hy.1 _))

theorem averaged_mono {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) :
    averaged u a ≤ averaged u b := by
  have hb := ha.trans hab
  apply integral_mono_on (μ := volume) zero_le_one
    ((show Continuous (fun y : ℝ => exp (-u*y^a)) by fun_prop (disch := exact ha)).intervalIntegrable _ _)
    ((show Continuous (fun y : ℝ => exp (-u*y^b)) by fun_prop (disch := exact hb)).intervalIntegrable _ _)
  intro y hy
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow_of_exponent_ge' hy.1 hy.2 ha hab) (neg_nonpos.mpr hu))

namespace Params
variable {u : Params} {p : Rates} {U W : Finset u.E} {B : Finset (Aux u.E)}
  {v : u.E} {Y : Finset u.E} {a : ℕ}

theorem branch_nn (u : Params) (B : Finset (Aux u.E)) (U : Finset u.E) (v : u.E)
    (Y : Finset u.E) (a : ℕ) : 0 ≤ u.branchPrice B U v Y a := by
  unfold branchPrice attachmentPrice
  split
  · exact mul_nonneg (exp_pos _).le (averaged_nn _ _)
  · exact zero_le_one

theorem branch_le (b : u.Numeric) (B : Finset (Aux u.E)) (U : Finset u.E)
    (v : u.E) (Y : Finset u.E) (a : ℕ) :
    u.branchPrice B U v Y a ≤ exp (u.s.alpha*u.s.tau) := by
  unfold branchPrice attachmentPrice
  split
  · exact mul_le_of_le_one_right (exp_pos _).le (averaged_le_one
      (mul_nonneg (mul_nonneg b.slack.positive (by positivity))
        (by unfold Aux.price; positivity)) (by positivity))
  · exact one_le_exp_iff.mpr (mul_nonneg b.slack.positive b.slack.cutoff)

theorem branch_mono (b : u.Numeric) (ha : 0 < a) (haf : a ≤ u.f) (hf : u.f < u.s.m) :
    u.branchPrice B U v Y a ≤ u.branchPrice B U v Y u.f := by
  have f0 := ha.trans_le haf
  unfold branchPrice
  split
  · simp only [attachmentPrice,nominal,if_neg ha.ne',if_neg f0.ne']
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply averaged_mono (mul_nonneg (mul_nonneg b.slack.positive (by positivity))
      (by unfold Aux.price; positivity)) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hf))
      (Nat.cast_le.mpr (Nat.sub_le_sub_left haf _))
  exact le_rfl

def factor (u : Params) (p : Rates) := p.z / ((u.s.m:ℝ)*u.degreeMaximal)

structure BranchInputs (u : Params) (p : Rates) (ε : ℝ) (B : Finset (Aux u.E)) (U : Finset u.E) :
    Prop where
  num : u.Numeric
  space : u.Space
  count : (B.image Aux.pivot).card ≤ u.s.cap
  labels : u.labels = p.labels
  degree : 0 < u.degreeMaximal
  arity : 0 < u.f
  half : 2*u.f ≤ u.s.m
  bonus : exp (u.s.alpha*u.s.tau) = p.bonus
  rare : u.Rare B U ε
  good : ∀ X ∈ u.K.blocks, u.regular B X → ∀ a ≤ u.f,
    (∑ v ∈ X, ∑ Y ∈ u.options U v, u.branchPrice B U v Y a) ≤
      u.s.m * (u.degreeMaximal:ℝ) * (if a = 0 then p.β else p.c)

end Params

namespace Standard
theorem inputs {x ε : ℝ} {p : Rates} (c : Cert x p) (he : 0 < ε) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin → u.BranchInputs p ε B U := by
  filter_upwards [numeric c,space x p,k_le_threshold x,half_arity,
    rare_eventually c he,regular_parent c,size_limit.eventually (eventually_gt_atTop 1)]
    with k b s hn hf r g m
  intro u U W B pin scenario
  exact ⟨b,s,Params.old_cap scenario,rfl,Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_floor hn) 2),
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (log_pos m)),hf,rfl,
    r U W B pin scenario,g B U⟩

end Standard
end
end Round2
