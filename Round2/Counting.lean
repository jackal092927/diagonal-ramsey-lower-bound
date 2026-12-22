module

public import Round2.RootPrice

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
namespace Round2
open scoped Classical
noncomputable section
namespace Aux

variable {E V : Type} [DecidableEq E] [Fintype E] {K : Geometry E V}
  {U W : Finset E} {B : Finset (Aux E)} {J : Finset (Test E)} {g : Rule E}
  {pin : Set (Data E)} {s : Scale} {n : ℕ} [NeZero n]

def costSum (D : Table K B J U W) (g : Rule E) (s : Scale) (n : ℕ)
    (pin : Set (Data E)) : ℝ :=
  (∑ A : ↥(supports g s U W), (cond (draw E n) pin).real (g.exceptional J A.val W)) +
    ∑ d : ↥D.trees, 3 * ∏ i ∈ d.val.tree.nodes, d.val.nodeCost s n i

theorem cost_bound (D : Table K B J U W) (ha : 0 ≤ s.alpha) (ready : Ready K g B J)
    (hp : K.p ∈ Set.Icc (0:ℝ) 1)
    (ok : pin = Set.univ ∨ ∃ a : Aux E, pin = a.event ∧ W = a.supp ∧
      0 ≤ a.threshold ∧ a.threshold ≤ 1/3) :
    localSum D g s n pin ≤ costSum D g s n pin := by
  refine (factor_bound D ha ready ok).trans ?_
  unfold factored costSum
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro d _
  obtain ⟨P,hP,w,t,m,sel,mark,h⟩ := D.real d.val d.property
  have leg : d.val.Legal K U W B := by
    rw [h]
    exact Marking.legal_make (ready.fit _ hP) sel.1 mark
  have occ : d.val.tree.Occurs d.val.test w U W := by rw [h]; exact sel.1
  have ht := leg.threshold
  exact mul_le_mul_of_nonneg_left (Marking.tree_price leg occ
    (hp.1.trans ht.ge) (ht.le.trans hp.2) ha) (by norm_num)

end Aux

namespace Standard
/-- Counting bound proved in MarkedBound after evaluating group integrals.
The sum combines actual instances, so isomorphisms have to be counted carefully. -/
def CountEstimate (x : ℝ) (p : Rates) :=
  ∀ᶠ k in Filter.atTop, let u := params x p k
    ∀ U W B pin, u.Scenario U W B pin →
      ∃ D : Aux.Table u.K B u.allTests U W, Aux.costSum D u.tests u.s u.labels pin ≤ rhs x p k

theorem estimate_of_count {x : ℝ} {p : Rates} (c : Cert x p) (h : CountEstimate x p) :
    EstimateD x p := by
  filter_upwards [h,numeric c,space x p,size_limit.eventually (Filter.eventually_ge_atTop 1)]
    with k a b room hm
  let u := params x p k
  letI : NeZero u.labels := ⟨b.tags⟩
  intro U W B pin scenario
  obtain ⟨D,hD⟩ := a U W B pin scenario
  obtain ⟨_,ready,_⟩ := u.prepare room scenario
  have hp : u.K.p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm)) (Nat.cast_nonneg _),
      b.low.trans (by norm_num)⟩
  refine ⟨D,(Aux.cost_bound (n := u.labels) D b.slack.positive ready hp ?_).trans hD⟩
  rcases scenario with ⟨_,_,_,_,e⟩ | ⟨a,v,_,_,e1,e2⟩
  · exact Or.inl e
  · have f := (v.each a (mem_insert_self _ _)).2.2.2.2
    exact Or.inr ⟨a,e2,e1,f.1,f.2.trans b.low⟩

theorem fixed_of_count (h : CountEstimate (17/40) fixed) : FixedClaim :=
  fixed_of_estimate (estimate_of_count cert_fixed h)

theorem family_of_count
    (h : ∀ x : ℝ, 0 < x → x < xi → ∃ p, Cert x p ∧ CountEstimate x p) :
    FamilyClaim ∧ LimitClaim := by
  apply family_of_estimate
  intro x hx hxi
  obtain ⟨p,c,e⟩ := h x hx hxi
  exact ⟨p,c,estimate_of_count c e⟩

end Standard
end
end Round2
