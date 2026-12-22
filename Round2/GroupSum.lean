module

public import Round2.NodeFactors
public import Round2.LocalEstimate

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
namespace Round2
noncomputable section
open scoped Classical
namespace Aux
variable {E V : Type} [DecidableEq E] [Fintype E] {K : Geometry E V}
  {U W : Finset E} {B : Finset (Aux E)} {J : Finset (Test E)} {g : Rule E}
  {pin : Set (Data E)} {s : Scale} {n : ℕ} [NeZero n]

def factored (D : Table K B J U W) (g : Rule E) (s : Scale) (n : ℕ)
    (pin : Set (Data E)) : ℝ :=
  (∑ A : ↥(supports g s U W), (cond (draw E n) pin).real (g.exceptional J A.val W)) +
  ∑ d : ↥D.trees, 3 * ∏ i ∈ d.val.tree.nodes, ∫ w, d.val.factor s i w ∂draw E n

theorem factor_bound (D : Table K B J U W) (ha : 0 ≤ s.alpha) (ready : Ready K g B J)
    (ok : pin = Set.univ ∨ ∃ a : Aux E, pin = a.event ∧ W = a.supp ∧
      0 ≤ a.threshold ∧ a.threshold ≤ 1/3) :
    localSum D g s n pin ≤ factored D g s n pin := by
  unfold localSum factored
  dsimp only
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro d _
  obtain ⟨P,hP,w,t,m,sel,mark,h⟩ := D.real d.val d.property
  have leg : d.val.Legal K U W B := by
    rw [h]
    exact Marking.legal_make (ready.fit _ hP) sel.1 mark
  have occ : d.val.tree.Occurs d.val.test w U W := by rw [h]; exact sel.1
  have sub : d.val.Q ⊆ d.val.tree.support := by
    intro v hv
    obtain ⟨r,hr,hn,rfl,_⟩ := leg.eligible v hv
    exact mem_biUnion.mpr ⟨r,hr,(mem_sdiff.mp (occ.entry r hr hn).1).1⟩
  exact Marking.integrated_factors s ha occ sub ok

end Aux

namespace Standard

/-- A stronger sufficient condition with the single-hit factor paid and
the integral over each marked tree replaced by separate node integrals. -/
def FactoredEstimate (x : ℝ) (p : Rates) :=
  ∀ᶠ k in Filter.atTop, let u := params x p k
    ∀ U W B pin, u.Scenario U W B pin →
      ∃ D : Aux.Table u.K B u.allTests U W, Aux.factored D u.tests u.s u.labels pin ≤ rhs x p k

theorem estimate_of_factored {x : ℝ} {p : Rates} (c : Cert x p) (h : FactoredEstimate x p) :
    EstimateD x p := by
  filter_upwards [h,numeric c,space x p] with k a b room
  let u := params x p k
  letI : NeZero u.labels := ⟨b.tags⟩
  intro U W B pin scenario
  obtain ⟨D,hD⟩ := a U W B pin scenario
  obtain ⟨_,ready,_⟩ := u.prepare room scenario
  refine ⟨D,(Aux.factor_bound (n := u.labels) D b.slack.positive ready ?_).trans hD⟩
  rcases scenario with ⟨_,_,_,_,e⟩ | ⟨a,v,_,_,e1,e2⟩
  · exact Or.inl e
  · have f := (v.each a (mem_insert_self _ _)).2.2.2.2
    exact Or.inr ⟨a,e2,e1,f.1,f.2.trans b.low⟩

theorem fixed_of_factored (h : FactoredEstimate (17/40) fixed) : FixedClaim :=
  fixed_of_estimate (estimate_of_factored cert_fixed h)

end Standard
end
end Round2
