module

public import Round2.Tails
public import Round2.Overhead

@[expose] public section

/-! Interface to (D). Tails supplies the scalar estimate and MarkedBound
proves the inequality on actual local integrals. -/
namespace Round2
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Params
variable (u : Params)

def SumBound (a : ℝ) : Prop :=
  ∀ U W B pin, u.Scenario U W B pin →
    ∃ D : Aux.Table u.K B u.allTests U W, Aux.localSum D u.tests u.s u.labels pin ≤ a

theorem width (b : u.Numeric) {U W B pin} (h : u.Scenario U W B pin) :
    W.card ≤ u.s.m := by
  rcases h with ⟨x,_,rfl,_⟩ | ⟨a,old,_,_,rfl,_⟩
  · rw [card_singleton]
    exact (show 1 ≤ 2 by decide).trans (u.counts b).large
  · exact (card_le_card (erase_subset _ _)).trans
      ((u.counts b).uniform _ (old.each a (mem_insert_self _ _)).1).le

end Params

namespace Standard

def EstimateD (x : ℝ) (p : Rates) :=
  ∀ᶠ k in atTop, (params x p k).SumBound (rhs x p k)

theorem price_of_estimate {x : ℝ} {p : Rates} (c : Cert x p) (h : EstimateD x p) :
    LocalBound x p := by
  filter_upwards [numeric c, overhead_bound c, rhs_small c,h] with k b ho hr sum
  let u := params x p k
  intro U W B pin scenario
  obtain ⟨D,hD⟩ := sum U W B pin scenario
  have he := ho W (u.width b scenario)
  refine ⟨D,?_⟩
  have h0 : 0 < overhead u.s (Aux.sizeCost u.tests u.s)
      (Aux.massCost u.tests u.s W u.d₂) := exp_pos _
  refine (mul_le_mul_of_nonneg_left hD h0.le).trans ?_
  by_cases hnn : 0 ≤ rhs x p k
  · exact (mul_le_mul_of_nonneg_right he.le hnn).trans hr
  · exact (mul_nonpos_of_nonneg_of_nonpos h0.le (le_of_not_ge hnn)).trans b.slack.epsilon

/-- This theorem is conditional on the local sum inequality. -/
theorem fixed_of_estimate (h : EstimateD (17/40) fixed) : FixedClaim :=
  fixed_of_local (price_of_estimate cert_fixed h)

theorem family_of_estimate
    (h : ∀ x : ℝ, 0 < x → x < xi → ∃ p, Cert x p ∧ EstimateD x p) :
    FamilyClaim ∧ LimitClaim := by
  apply family_of_local
  intro x hx hxi
  obtain ⟨p,c,e⟩ := h x hx hxi
  exact ⟨p,c,price_of_estimate c e⟩

end Standard
end
end Round2
