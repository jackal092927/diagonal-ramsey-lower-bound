module

public import Round2.Decay

@[expose] public section

namespace Round2.Edge
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

/-- For two old cliques, a new block misses every pair between the two
exclusive parts, even if all its vertices are old. -/
theorem missing_cross (X F Z : Finset V) :
    (clique Z ∩ (clique X ∪ clique F)).card +
      (Z ∩ (X \ F)).card * (Z ∩ (F \ X)).card =
      (Z ∩ (X ∪ F)).card.choose 2 := by
  let A := Z ∩ X
  let B := Z ∩ F
  have a : Z ∩ (X \ F) = A \ B := by
    ext e
    simp only [A,B,mem_inter,mem_sdiff]
    tauto
  have b : Z ∩ (F \ X) = B \ A := by
    ext e
    simp only [A,B,mem_inter,mem_sdiff]
    tauto
  rw [a,b,inter_union_distrib_left,inter_clique,inter_clique,inter_union_distrib_left]
  change (clique A ∪ clique B).card + (A \ B).card * (B \ A).card = (A ∪ B).card.choose 2
  have c := card_union_add_card_inter (clique A) (clique B)
  rw [block_overlap,card_clique,card_clique] at c
  have d := card_sdiff_add_card_inter A B
  have e := card_sdiff_add_card_inter B A
  rw [inter_comm] at e
  have f := card_union_add_card_inter A B
  have i : (A ∪ B).card = (A \ B).card + (B \ A).card + (A ∩ B).card := by omega
  rw [← Nat.cast_inj (R := ℝ),Nat.cast_add,Nat.cast_mul,i]
  rw [← Nat.cast_inj (R := ℝ)] at c
  rw [← d,← e] at c
  push_cast at c ⊢
  simp only [Nat.cast_choose_two,Nat.cast_add] at c ⊢
  linarith only [c]

def options (X F : Finset V) (k l b : ℕ) :=
  ((((univ \ (X ∪ F)).powersetCard (k-l)) ×ˢ
    ((X \ F).powersetCard b)) ×ˢ F.powersetCard (l-b)).image
      fun a => clique ((a.1.1 ∪ a.1.2) ∪ a.2)

theorem options_count {X F : Finset V} (hx : X.card = k) (hf : F.card = k) (l b : ℕ) :
    (options X F k l b).card ≤ (Fintype.card V-k).choose (k-l) * k.choose b * k.choose (l-b) := by
  refine card_image_le.trans ?_
  rw [card_product,card_product,card_powersetCard,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ,hf]
  have one : k ≤ (X ∪ F).card := hx ▸ card_le_card subset_union_left
  have two : (X \ F).card ≤ k := (card_le_card sdiff_subset).trans hx.le
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_choose _ (Nat.sub_le_sub_left one _))
    (Nat.choose_le_choose _ two))

theorem options_mem (X F : Finset V) {Z : Finset V} (hz : Z.card = k) :
    clique Z ∈ options X F k (Z ∩ (X ∪ F)).card (Z ∩ (X \ F)).card := by
  let A := Z \ (X ∪ F)
  let B := Z ∩ (X \ F)
  let C := Z ∩ F
  have union : B ∪ C = Z ∩ (X ∪ F) := by
    ext e
    simp only [B,C,mem_union,mem_inter,mem_sdiff]
    tauto
  have dis : Disjoint B C := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp t).2
  have cnt := card_union_of_disjoint dis
  rw [union] at cnt
  refine mem_image.mpr ⟨((A,B),C),mem_product.mpr ⟨mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),?_⟩,
    mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩,mem_powersetCard.mpr
    ⟨inter_subset_right,?_⟩⟩,?_⟩
  · change (Z \ (X ∪ F)).card = _
    have := card_sdiff_add_card_inter Z (X ∪ F)
    omega
  · change C.card = (Z ∩ (X ∪ F)).card - B.card
    omega
  · change clique (A ∪ B ∪ C) = _
    rw [union_assoc,union,sdiff_union_inter]

end
end Round2.Edge
