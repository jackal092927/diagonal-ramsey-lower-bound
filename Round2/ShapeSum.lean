module

public import Round2.Positions
public import Round2.Masks
public import Round2.Representatives

@[expose] public section

namespace Round2
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

namespace Params
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)} {pin : Set (Data u.E)}
variable (D : Aux.Table u.K B u.allTests U W)

def shapeSum (u : Params) {U W : Finset u.E} {B : Finset (Aux u.E)}
    (D : Aux.Table u.K B u.allTests U W) (pin : Set (Data u.E)) :=
  (∑ A : ↥(Aux.supports u.tests u.s U W),
    (cond u.law pin).real (u.tests.exceptional u.allTests A.val W)) +
    ∑ d : ↥D.trees, 3 * d.val.shapeCost u.s u.labels

theorem test_data (b : u.Numeric) {d : Aux.Marking u.E} (h : d ∈ D.trees) :
    (∀ Y, d.test.blocks Y ↔ Y ∈ u.K.blocks) ∧ d.test.p = u.p ∧ d.test.arity = u.f ∧
    d.test.tag ∈ Ico 1 (u.labels+1) := by
  obtain ⟨P,hp,w,t,i,_,_,rfl⟩ := D.real d h
  rcases mem_insert.mp hp with rfl | hj
  · exact ⟨fun _ => Iff.rfl,rfl,rfl,mem_Ico.mpr ⟨le_rfl,by
      change 1 < u.labels + 1
      have := b.tags
      omega⟩⟩
  · obtain ⟨j,hj2,rfl⟩ := mem_image.mp hj
    exact ⟨fun _ => Iff.rfl,rfl,rfl,hj2⟩

theorem all_masks (b : u.Numeric) {d : Aux.Marking u.E} (h : d ∈ D.trees)
    (S : Finset ℕ) : (∏ i ∈ S, (tagLaw u.labels).real (d.tagSet i)) =
      Aux.Marking.maskPrice u.labels S (S ∩ d.tagged) := by
  letI : NeZero u.labels := ⟨b.tags⟩
  exact d.mask_product (test_data D b h).2.2.2 S

theorem shape_bound (b : u.Numeric) (hf : 2*u.f ≤ u.s.m) (pin : Set (Data u.E)) :
    Aux.costSum D u.tests u.s u.labels pin ≤ u.shapeSum D pin := by
  unfold Aux.costSum shapeSum
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro d _
  obtain ⟨w,⟨o,_⟩,_⟩ := D.realized d.property
  obtain ⟨hv,hp,ha,_⟩ := test_data D b d.property
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Aux.Marking.normalize_tree o
  · exact fun i hi => (u.counts b).uniform _ ((hv _).mp (o.valid i hi).1)
  · exact (show 1 ≤ 2 by decide).trans (u.counts b).large
  · rw [ha]; exact hf
  · rw [hp]; exact b.low.trans (by norm_num)

end Params

namespace Standard

theorem half_arity : ∀ᶠ k : ℕ in atTop, 2 * arity (k.choose 2) ≤ k.choose 2 := by
  filter_upwards [arity_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    size_limit.eventually (eventually_gt_atTop 0)] with k a b
  have le := (div_lt_iff₀ b).mp a
  exact_mod_cast (show 2 * (arity (k.choose 2) : ℝ) ≤ k.choose 2 by linarith)

/-- The reduction is available with no repeated key in the actual table.
It stops before bounding the sum over the different marked embeddings. -/
theorem normalized_tables {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin →
        ∃ D : Aux.Table u.K B u.allTests U W,
          Set.InjOn (Aux.Marking.key (E := u.E)) ↑D.trees ∧
          Aux.localSum D u.tests u.s u.labels pin ≤ Aux.costSum D u.tests u.s u.labels pin ∧
          Aux.costSum D u.tests u.s u.labels pin ≤ u.shapeSum D pin := by
  filter_upwards [numeric c,space x p, half_arity,
    size_limit.eventually (eventually_ge_atTop 1)] with k b room h hm
  intro u
  letI : NeZero u.labels := ⟨b.tags⟩
  intro U W B pin scenario
  obtain ⟨D,inj⟩ := Aux.reduced_table u.K B u.allTests U W
  obtain ⟨_,ready,_⟩ := u.prepare room scenario
  have hp : u.K.p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm)) (Nat.cast_nonneg _),
      b.low.trans (by norm_num)⟩
  refine ⟨D,inj,Aux.cost_bound (n := u.labels) D b.slack.positive ready hp ?_,
    Params.shape_bound D b h pin⟩
  rcases scenario with ⟨_,_,_,_,e⟩ | ⟨a,v,_,_,e1,e2⟩
  · exact Or.inl e
  · have f := (v.each a (mem_insert_self _ _)).2.2.2.2
    exact Or.inr ⟨a,e2,e1,f.1,f.2.trans b.low⟩

end Standard
end
end Round2
