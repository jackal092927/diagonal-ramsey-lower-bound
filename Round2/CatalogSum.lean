module

public import Round2.CatalogBounds

@[expose] public section

namespace Round2.Params
open Finset Real Packet
open scoped Classical
noncomputable section
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U X : Finset u.E}

namespace BranchInputs
variable (b : u.BranchInputs p ε B U)
include b

theorem pos : 0 < (u.s.m:ℝ) * u.degreeMaximal :=
  mul_pos (Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le (u.counts b.num).large))
    (Nat.cast_pos.mpr b.degree)

theorem factor_eq : u.factor p * ((u.s.m:ℝ)*u.degreeMaximal) = p.z :=
  div_mul_cancel₀ _ b.pos.ne'

theorem bump_sum (v : u.E) :
    ∑ Y ∈ u.options U v, u.bump p B Y ≤ (u.degreeMaximal:ℝ) * (ε*p.extra) := by
  unfold bump
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (b.rare v)
    (show 0 ≤ p.extra by unfold Rates.extra Rates.bonus; positivity)).trans (le_of_eq (by ring))

theorem opt_sum (v : u.E) {r : ℝ} (hr : 0 ≤ r) :
    ∑ Y ∈ u.options U v, (r + u.bump p B Y) ≤ (u.degreeMaximal:ℝ) * (r+ε*p.extra) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
  have le := u.options_le (by have := b.num.large; omega) U v
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hr) (b.bump_sum v)

theorem all_branch (hx : X ∈ u.K.blocks) (a : ℕ) (ha : a ≤ u.f) :
    (∑ v ∈ X, ∑ Y ∈ u.options U v, u.branchPrice B U v Y a) ≤
      u.s.m * (u.degreeMaximal:ℝ) *
        (if u.regular B X then (if a = 0 then p.β else p.c) else p.bonus) := by
  split
  · exact b.good _ hx ‹_› _ ha
  rw [mul_assoc,← (u.counts b.num).uniform _ hx,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  refine le_trans (sum_le_sum (g := fun _ => p.bonus)
    (fun Y _ => (branch_le b.num B U v Y a).trans b.bonus.le)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u.options_le
    (by have := b.num.large; omega) U v)) (exp_pos _).le

theorem clean_sum (c : Cert x p) (e : p.Margin ε) (hx : X ∈ u.K.blocks) :
    (∑ v ∈ X, ∑ Y ∈ u.options U v,
      u.factor p * (u.discount p B U v Y + u.bump p B Y)) ≤ u.cleanCap p B X := by
  have lim : ∑ v ∈ X, ∑ Y ∈ u.options U v, u.bump p B Y ≤
      u.s.m * (u.degreeMaximal:ℝ) * (ε*p.extra) := by
    refine (sum_le_sum (fun v _ => b.bump_sum v)).trans ?_
    rw [sum_const,nsmul_eq_mul,(u.counts b.num).uniform _ hx,mul_assoc]
  have l := b.all_branch hx 0 (Nat.zero_le _)
  have r := b.all_branch hx u.f le_rfl
  simp only [if_true] at l
  simp only [if_neg b.arity.ne'] at r
  have g := sub_nonneg.mpr (one_le_exp_iff.mpr c.apos.le)
  simp only [discount,← mul_sum,sum_add_distrib,← sum_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add l (mul_le_mul_of_nonneg_right r g)) lim) (u.factor_nn c)).trans ?_
  rw [mul_assoc (u.s.m * (u.degreeMaximal:ℝ)),← mul_add,← mul_add,← mul_assoc,b.factor_eq]
  unfold cleanCap
  split
  · exact e.clean
  · rw [show p.bonus + p.bonus*(exp p.a-1) = p.bonus * exp p.a by ring]
    apply le_add_of_nonneg_of_le zero_le_one
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (by linarith) (exp_le_exp.mpr (le_add_of_nonneg_right c.vpos.le))
        (exp_pos _).le (by linarith [c.bonus_ge])) e.small) c.zpos.le

theorem dirty_sum (c : Cert x p) (e : p.Margin ε) (hx : X ∈ u.K.blocks) :
    (∑ v ∈ X, ∑ Y ∈ u.options U v, u.factor p * (p.activeStep + u.bump p B Y)) ≤
      u.dirtyCap p B X := by
  have g := sub_nonneg.mpr (one_le_exp_iff.mpr c.vpos.le)
  have n : 0 ≤ p.activeStep := by unfold Rates.activeStep; positivity
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ => b.opt_sum v n))
    (u.factor_nn c)).trans ?_
  rw [sum_const,nsmul_eq_mul,(u.counts b.num).uniform _ hx,← mul_assoc
    (u.s.m:ℝ),← mul_assoc,b.factor_eq]
  unfold dirtyCap
  split
  · exact e.active
  · apply le_add_of_nonneg_of_le zero_le_one
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ e.small) c.zpos.le
    have l : exp (p.a+p.v)/p.labels ≤ exp (p.a+p.v) :=
      div_le_self (exp_pos _).le (Nat.one_le_cast.mpr (by have := c.tags; omega))
    have r := mul_le_mul_of_nonneg_left (sub_le_self (exp p.v) zero_le_one) (exp_pos p.a).le
    rw [← exp_add] at r
    unfold Rates.activeStep
    nlinarith only [l,r,mul_nonneg (zero_le_one.trans c.bonus_ge) (exp_pos (p.a+p.v)).le]

end BranchInputs

end
end Round2.Params
