module

public import Round2.Duo
public import Round2.TwinBound

@[expose] public section

namespace Round2
open Finset Rule
open scoped Classical
noncomputable section

namespace Edge
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}
  {L : Finset (Finset (Edge V))} {X W F : Finset (Edge V)}

theorem twin_nn (k : ℕ) : 0 ≤ twinCap k := by unfold twinCap squareCap; positivity

theorem second_heavy (x : X ∈ blocks V k) (f : F ∈ blocks V k) (sub : W ⊆ X)
    (s : L ⊆ blocks V k) (hk : k ≤ Fintype.card V)
    (lo : power k ^ 2 ≤ (Fintype.card V:ℝ))
    (hi : (Fintype.card V:ℝ) ≤ (k:ℝ)^2 * power k ^ 2)
    (hl : loadAt (Fintype.card V) k ≤ 1) (hs : small k ≤ 1) :
    ∑ G ∈ after L W F, hitWeight (k.choose 2) (W ∪ F) G ≤ twinCap k := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp x
  obtain ⟨B,hB,rfl⟩ := mem_image.mp f
  refine le_trans ?_ (twin_bound (mem_powersetCard.mp hA).2 (mem_powersetCard.mp hB).2
    hk lo hi hl hs (after L W (clique B)) ?_)
  · apply sum_le_sum
    intro Y _
    have inter := inter_subset_inter (Subset.refl Y) (union_subset_union sub (Subset.refl (clique B)))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card inter))
      (by unfold Aux.price; positivity)
  · intro Y h
    obtain ⟨g,_,d,_⟩ := mem_filter.mp h
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp (s g)
    refine ⟨Z,(mem_powersetCard.mp hZ).2,rfl,le_trans ?_
      (card_le_card (inter_subset_inter (Subset.refl Z) (show B ⊆ A ∪ B from subset_union_right)))⟩
    rw [block_overlap] at d
    by_contra! low
    have h2 := Nat.choose_le_choose 2 (show (Z ∩ B).card ≤ 2 by omega)
    rw [Nat.choose_self] at h2
    omega

theorem second_light (f : F ∈ blocks V k) (s : L ⊆ blocks V k)
    (le : (F ∩ W).card ≤ 1) (m : ℕ) :
    ∑ G ∈ after L W F, hitWeight m (W ∪ F) G ≤ 2 * overlapBound (Fintype.card V) k m := by
  have sub : after L W F ⊆ (blocks V k).erase F := fun _ h =>
    mem_erase.mpr ⟨(mem_filter.mp h).2.1,s (mem_filter.mp h).1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans (b := ∑ G ∈ (blocks V k).erase F, Aux.multiple F G m) (show ∑ G ∈ after L W F, Aux.multiple F G m ≤ _ from ?_) (multi_bound f m)) (by norm_num))
  · rw [mul_sum]
    apply sum_le_sum
    intro G hg
    obtain ⟨_,_,two,g⟩ := mem_filter.mp hg
    have bound : (G ∩ (W ∪ F)).card ≤ 1 + (G ∩ F).card := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add (g.trans le) le_rfl)
    rw [hitWeight,Aux.multiple,if_pos two,← mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (by unfold Aux.price; positivity)
  · apply sum_le_sum_of_subset_of_nonneg sub
    intro _ _ _
    unfold Aux.multiple Aux.price
    split <;> positivity

end Edge
end
end Round2
