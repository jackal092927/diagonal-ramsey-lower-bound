module

public import Round2.Single

@[expose] public section

namespace Round2.Params
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)} {pin : Set (Data u.E)}

def available (u : Params) (U : Finset u.E) := u.K.blocks.filter fun S => S ⊆ U

def touching (u : Params) (W : Finset u.E) := u.K.blocks.filter fun S => ¬Disjoint S W

theorem touch_count (b : u.Numeric) (W : Finset u.E) :
    (u.touching W).card ≤ W.card * (u.n-2).choose (u.k-2) := by
  let J := fun e => u.K.blocks.filter fun S => e ∈ S
  have sub : u.touching W ⊆ W.biUnion J := by
    intro S h
    obtain ⟨bl,t⟩ := mem_filter.mp h
    obtain ⟨e,he,hw⟩ := not_disjoint_iff.mp t
    exact mem_biUnion.mpr ⟨e,hw,mem_filter.mpr ⟨bl,he⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le_card_mul W J _ ?_)
  intro e _
  have := b.large
  have t := Edge.through e (show 2 ≤ u.k by omega)
  rw [Fintype.card_fin] at t
  exact t

theorem pin_overlap (scenario : u.Scenario U W B pin) :
    ∑ S ∈ u.available U, Aux.multiple W S u.s.m ≤ Edge.overlapBound u.n u.k u.s.m := by
  rcases scenario with ⟨x,_,rfl,_⟩ | ⟨a,h,_,_,rfl,_⟩
  · refine (sum_nonpos fun S _ => ?_).trans (Edge.overlap_nn _ _ _)
    have le := card_le_card (inter_subset_right (s₁ := S) (s₂ := {x}))
    rw [card_singleton] at le
    rw [Aux.multiple,if_neg (by omega)]
  · have f := h.each a (mem_insert_self _ _)
    have sub : u.available U ⊆ u.K.blocks.erase a.block := by
      intro S hs
      obtain ⟨g,t⟩ := mem_filter.mp hs
      exact mem_erase.mpr ⟨fun eq => f.2.2.1 (t (eq.symm ▸ f.2.1)),g⟩
    have lim := Edge.multi_bound (V := Fin u.n) (k := u.k) f.1 u.s.m
    rw [Fintype.card_fin] at lim
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub ?_).trans lim)
    · apply sum_le_sum
      intro S _
      have inc := card_le_card (inter_subset_inter (Subset.refl S)
        (show a.supp ⊆ a.block from erase_subset _ _))
      unfold Aux.multiple Aux.price
      split
      · rename_i ht
        rw [if_pos (ht.trans inc)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) inc) (by positivity)
      · split <;> positivity
    · intro S _ _
      unfold Aux.multiple Aux.price
      split <;> positivity

def manySum (u : Params) (U W : Finset u.E) (pin : Set (Data u.E)) :=
  ∑ S ∈ Aux.supports u.tests u.s U W, (cond u.law pin).real {w | u.tests.Many S w}

theorem many_bound (b : u.Numeric) (room : u.Space)
    (scenario : u.Scenario U W B pin) (h0 : 0 ≤ u.p) :
    u.manySum U W pin ≤
      8 * W.card * Edge.loadAt u.n u.k * ((1+7*u.p)^u.s.m / 4^u.f) +
      (1+u.p)^u.s.m * Edge.overlapBound u.n u.k u.s.m := by
  letI : NeZero u.labels := ⟨b.tags⟩
  obtain ⟨_,_,hp,hl⟩ := u.prepare room scenario
  have h1 : u.p ≤ 1 := b.low.trans (by norm_num)
  let a := 8 * Aux.price u.s.m * ((1+7*u.p)^u.s.m / 4^u.f)
  let d := (1+u.p)^u.s.m
  let Z := Aux.supports u.tests u.s U W
  let L := fun S => if S ∈ u.touching W then a else 0
  let H := fun S => if S ∈ u.available U then d * Aux.multiple W S u.s.m else 0
  have ha : 0 ≤ a := by unfold a Aux.price; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hl0 (S) : 0 ≤ L S := ite_nonneg ha le_rfl
  have hh0 (S) : 0 ≤ H S := by
    unfold H Aux.multiple Aux.price
    split
    · split <;> positivity
    exact le_rfl
  have major : u.manySum U W pin ≤ ∑ S ∈ Z, (L S + H S) := by
    apply sum_le_sum
    intro S hs
    obtain ⟨s,_,t⟩ := mem_filter.mp hs
    by_cases g : S ∈ u.K.blocks
    · have hm := (u.counts b).uniform _ g
      obtain ⟨e,he,hw⟩ := not_disjoint_iff.mp t
      have hit := card_pos.mpr (show (S ∩ W).Nonempty from ⟨e,mem_inter.mpr ⟨he,hw⟩⟩)
      by_cases one : (S ∩ W).card = 1
      · refine le_add_of_le_of_nonneg ?_ (hh0 S)
        rw [show L S = a from if_pos (mem_filter.mpr ⟨g,t⟩)]
        have lim := Rule.many_single (K := u.tests) (n := u.labels) hp hl h0 h1 one
        rw [hm] at lim
        exact lim
      · refine le_add_of_nonneg_of_le (hl0 S) ?_
        rw [show H S = _ from if_pos (show S ∈ u.available U from
          mem_filter.mpr ⟨g,mem_powerset.mp s⟩)]
        have lim := Rule.many_multiple (K := u.tests) (n := u.labels) (S := S)
          hp hl h0 h1 (by omega) (Subset.refl W)
        rw [hm] at lim
        exact lim
    · have empty : {w | u.tests.Many S w} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => g h.1
      rw [empty,measureReal_empty]
      exact add_nonneg (hl0 S) (hh0 S)
  rw [sum_add_distrib] at major
  refine major.trans (add_le_add ?_ ?_)
  · unfold L
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sub : Z.filter (fun S => S ∈ u.touching W) ⊆ u.touching W :=
      fun _ h => (mem_filter.mp h).2
    have ht := (card_le_card sub).trans (touch_count b W)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) ha).trans ?_
    rw [Nat.cast_mul,Edge.loadAt,← b.size]
    unfold a
    exact le_of_eq (by ring)
  · unfold H
    rw [← sum_filter,← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pin_overlap scenario)) hd
    apply sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    intro S _ _
    unfold Aux.multiple Aux.price
    split <;> positivity

end
end Round2.Params
