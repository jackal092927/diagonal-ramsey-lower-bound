module

public import Round2.Rare

@[expose] public section

/-! Simultaneous scalar bounds for side branches rooted at a link of a
regular parent, and for those at a link of an unrestricted parent. Strict
slack in the certificate absorbs the small fraction of irregular children. -/
namespace Round2
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Rates
variable (p : Rates)

def bonus := exp (p.α*p.τ)
def goodA := (p.z*(p.β + p.c*(exp p.a-1)) + p.a)/2
def activeStep := exp (p.a+p.v)/p.labels + exp p.a*(exp p.v-1)
def broad := 1 + p.z*((2+p.bonus)*exp (p.a+p.v)+1)
def extra := (2+p.bonus)*exp (p.broad+p.broad)

structure Margin (ε : ℝ) : Prop where
  eps : 0 < ε
  small : ε*p.extra ≤ 1
  clean : p.z*(p.β + p.c*(exp p.a-1) + ε*p.extra) ≤ p.goodA
  active : p.z*(p.activeStep + ε*p.extra) ≤ p.v
  path : exp (p.goodA+p.v) + ε*p.extra ≤ exp (p.a+p.v)

end Rates

namespace Cert
variable {x : ℝ} {p : Rates} (c : Cert x p)
include c

theorem zpos : 0 < p.z := c.pos.trans c.radius
theorem bonus_ge : 1 ≤ p.bonus := one_le_exp_iff.mpr (mul_pos c.al c.ta).le
theorem beta_pos : 0 < p.β := (mul_pos (exp_pos _) (B_pos _)).trans c.leaf
theorem cpos : 0 < p.c := (mul_pos (exp_pos _) (C_pos _)).trans c.internal
theorem goodA_lt : p.goodA < p.a := by unfold Rates.goodA; linarith [c.clean]
theorem goodA_pos : 0 < p.goodA := by
  have l := sub_pos.mpr (one_lt_exp_iff.mpr c.apos)
  have := c.cpos
  have := c.beta_pos
  have := c.zpos
  have := c.apos
  unfold Rates.goodA
  positivity
theorem broad_pos : 0 < p.broad := by
  have := c.zpos
  unfold Rates.broad Rates.bonus
  positivity

theorem margin : ∃ ε, p.Margin ε := by
  let u := p.goodA / p.z - (p.β + p.c*(exp p.a-1))
  let v := p.v / p.z - p.activeStep
  let w := exp (p.a+p.v) - exp (p.goodA+p.v)
  have z := c.zpos
  have a : 0 < u := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ z,mul_comm]
    unfold Rates.goodA
    linarith only [c.clean]
  have b : 0 < v := sub_pos.mpr ((lt_div_iff₀ z).mpr ((mul_comm _ _).trans_lt c.active))
  have d : 0 < w := sub_pos.mpr (exp_lt_exp.mpr (add_lt_add_left c.goodA_lt _))
  let e := min 1 (min u (min v w))
  have ep : 0 < e := lt_min zero_lt_one (lt_min a (lt_min b d))
  have f : 0 < p.extra := by unfold Rates.extra Rates.bonus; positivity
  have eq : e / p.extra * p.extra = e := div_mul_cancel₀ _ f.ne'
  have e1 : e ≤ 1 := min_le_left _ _
  have eu : e ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have ev : e ≤ v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ew : e ≤ w := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e/p.extra,div_pos ep f,eq.le.trans e1,?_,?_,?_⟩
  · rw [eq,mul_comm,← le_div_iff₀ z]
    exact le_sub_iff_add_le'.mp eu
  · rw [eq,mul_comm,← le_div_iff₀ z]
    exact le_sub_iff_add_le'.mp ev
  · rw [eq]
    exact le_sub_iff_add_le'.mp ew

theorem pathMax_nn : 0 ≤ pathMax p :=
  div_nonneg (mul_nonneg c.zpos.le (exp_pos _).le) (sub_nonneg.mpr c.path.le)

theorem path_eq : p.z * exp (p.a+p.v) * (1 + pathMax p) = pathMax p := by
  unfold pathMax
  have hd := (sub_pos.mpr c.path).ne'
  field_simp
  ring

end Cert
end
end Round2
