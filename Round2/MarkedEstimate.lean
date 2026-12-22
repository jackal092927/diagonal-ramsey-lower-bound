module

public import Round2.PairTail
public import Round2.Parent

@[expose] public section

namespace Round2
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Params
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)}

def markedSum (u : Params) {U W : Finset u.E} {B : Finset (Aux u.E)}
    (D : Aux.Table u.K B u.allTests U W) :=
  ∑ d ∈ D.trees, 3 * d.shapeCost u.s u.labels

theorem split_shape (D : Aux.Table u.K B u.allTests U W) (pin : Set (Data u.E)) :
    u.shapeSum D pin = u.exceptionSum U W pin + u.markedSum D := by
  unfold shapeSum exceptionSum markedSum
  congr 1
  · exact Finset.sum_attach (Aux.supports u.tests u.s U W) (fun S =>
      (ProbabilityTheory.cond u.law pin).real (u.tests.exceptional u.allTests S W))
  · exact Finset.sum_attach D.trees (fun d => 3 * d.shapeCost u.s u.labels)

end Params
namespace Standard
variable {x : ℝ} {p : Rates}

def markedBudget (x : ℝ) (p : Rates) (k : ℕ) :=
  let m := k.choose 2
  3 * m * pathMax p *
    (1 / (m:ℝ)^50 + p.labels * rho x p k ^ (⌈(log m)^2⌉₊+1))

/-- This statement contains no remaining probabilities of exceptional events. -/
def MarkedEstimate (x : ℝ) (p : Rates) :=
  ∀ᶠ k in atTop, let u := params x p k
    ∀ U W B pin, u.Scenario U W B pin →
      ∀ D : Aux.Table u.K B u.allTests U W,
        Set.InjOn (Aux.Marking.key (E := u.E)) ↑D.trees → u.markedSum D ≤ markedBudget x p k

theorem count_of_marked (c : Cert x p) (h : MarkedEstimate x p) : CountEstimate x p := by
  filter_upwards [normalized_tables c,exception_bound c,h,
    size_limit.eventually (eventually_ge_atTop 11)] with k tabs ex mark hm
  intro u U W B pin scenario
  obtain ⟨D,inj,_,cost⟩ := tabs U W B pin scenario
  refine ⟨D,cost.trans ?_⟩
  rw [Params.split_shape]
  refine add_le_add ((ex U W B pin scenario).trans ?_) (mark U W B pin scenario D inj)
  have h1 : 11 ≤ (u.s.m:ℝ) := hm
  have hp : 0 < (u.s.m:ℝ) := by linarith
  change (11:ℝ) / (u.s.m:ℝ)^299 ≤ 1/(u.s.m:ℝ)^100
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (show (100:ℕ)+1 ≤ 299 by omega)

theorem fixed_of_marked (h : MarkedEstimate (17/40) fixed) : FixedClaim :=
  fixed_of_count (count_of_marked cert_fixed h)

theorem family_of_marked (h : ∀ x : ℝ, 0 < x → x < xi → ∃ p, Cert x p ∧ MarkedEstimate x p) :
    FamilyClaim ∧ LimitClaim := by
  apply family_of_count
  intro x hx hxi
  obtain ⟨p,c,e⟩ := h x hx hxi
  exact ⟨p,c,count_of_marked c e⟩

end Standard
end
end Round2
