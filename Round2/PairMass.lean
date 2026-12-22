module

public import Round2.PairSum

@[expose] public section

namespace Round2.Params
open Finset Rule
open scoped Classical
noncomputable section
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)} {pin : Set (Data u.E)}

structure PairInputs (u : Params) : Prop where
  enough : u.k ≤ u.n
  lower : Edge.power u.k ^ 2 ≤ (u.n:ℝ)
  upper : (u.n:ℝ) ≤ (u.k:ℝ)^2 * Edge.power u.k ^ 2
  load : Edge.loadAt u.n u.k ≤ 1
  small : Edge.small u.k ≤ 1

theorem second_price (b : u.Numeric) (h : u.PairInputs) (scenario : u.Scenario U W B pin)
    {F : Finset u.E} (f : F ∈ u.K.blocks) :
    hitWeight u.s.m W F * (∑ G ∈ after (u.available U) W F, hitWeight u.s.m (W ∪ F) G) ≤
      4*Aux.price u.s.m * Edge.overlapBound u.n u.k u.s.m +
        Aux.multiple W F u.s.m * Edge.twinCap u.k := by
  have s : u.available U ⊆ Edge.blocks (Fin u.n) u.k := filter_subset _ _
  have pn : 0 ≤ Aux.price u.s.m := by unfold Aux.price; positivity
  have on := Edge.overlap_nn u.n u.k u.s.m
  by_cases low : (F ∩ W).card ≤ 1
  · have a := Edge.second_light f s low u.s.m
    rw [Fintype.card_fin] at a
    have c : (2:ℝ)^(F ∩ W).card ≤ 2 := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) low
    rw [Aux.multiple,if_neg (by omega),zero_mul,add_zero]
    refine (mul_le_mul_of_nonneg_left a (hit_nn _ _ _)).trans ?_
    unfold hitWeight
    nlinarith only [mul_le_mul_of_nonneg_right c (mul_nonneg pn on)]
  · have lim : ∑ G ∈ after (u.available U) W F, hitWeight u.s.m (W ∪ F) G ≤ Edge.twinCap u.k := by
      rcases scenario with ⟨x,_,rfl,_⟩ | ⟨a,v,_,_,rfl,_⟩
      · exact (low ((card_le_card inter_subset_right).trans (card_singleton _).le)).elim
      · have fit := v.each a (mem_insert_self _ _)
        rw [b.size]
        exact Edge.second_heavy fit.1 f (erase_subset _ _) s
          (by rw [Fintype.card_fin]; exact h.enough)
          (by rw [Fintype.card_fin]; exact h.lower)
          (by rw [Fintype.card_fin]; exact h.upper)
          (by rw [Fintype.card_fin]; exact h.load) h.small
    rw [Aux.multiple,if_pos (by omega)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left lim (hit_nn _ _ _))

theorem pair_bound (b : u.Numeric) (h : u.PairInputs) (scenario : u.Scenario U W B pin)
    (hp : 0 ≤ u.p) :
    u.pairSum U W ≤ ((1+u.p)^u.s.m)^2 *
      ((4*u.s.m + Edge.twinCap u.k) * Edge.overlapBound u.n u.k u.s.m) := by
  let L := front (u.available U) W
  let P := Aux.price u.s.m
  let O := Edge.overlapBound u.n u.k u.s.m
  have pn : 0 ≤ P := by unfold P Aux.price; positivity
  have on : 0 ≤ O := Edge.overlap_nn _ _ _
  have tn := Edge.twin_nn u.k
  have sub : L ⊆ u.available U := filter_subset _ _
  have s : L ⊆ u.K.blocks := Subset.trans sub (filter_subset _ _)
  have first : (L.card:ℝ) * P ≤ u.s.m := by
    have incl : L ⊆ u.touching W := fun _ a => mem_filter.mpr ⟨s a,(mem_filter.mp a).2⟩
    have lc := (card_le_card incl).trans (touch_count b W)
    have hl := h.load
    rw [Edge.loadAt,← b.size] at hl
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lc) pn).trans ?_
    rw [Nat.cast_mul,mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hl).trans (Nat.cast_le.mpr (u.width b scenario))
  have mass : ∑ F ∈ L, Aux.multiple W F u.s.m ≤ O := by
    refine le_trans ?_ (pin_overlap scenario)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro _ _ _
    unfold Aux.multiple Aux.price
    split <;> positivity
  refine le_trans (pair_order hp (show 1 ≤ u.s.m from (show 1 ≤ 2 by decide).trans
    (u.counts b).large) (fun Y hy => (u.counts b).uniform Y (mem_filter.mp hy).1) W)
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (sum_le_sum (fun F hf => second_price b h scenario (s hf))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,add_mul]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_right mass tn).trans (mul_comm _ _).le)
  change (L.card:ℝ)*(4*P*O) ≤ 4*u.s.m*O
  nlinarith only [mul_le_mul_of_nonneg_right first on]

end
end Round2.Params
