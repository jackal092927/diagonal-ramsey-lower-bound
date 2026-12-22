module

public import Round2.Edges
public import Round2.Closure

@[expose] public section

namespace Round2.Edge
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {k D L : ℕ} {p : ℝ}

def geometry (V : Type) [DecidableEq V] [Fintype V] (k D L : ℕ) (p : ℝ) :
    Geometry (Edge V) V :=
  ⟨blocks V k, fun e v => v ∈ e.val, D, L, p⟩

theorem codegree (hk : 3 ≤ k) : Aux.Codegree (geometry V k D L p)
    ((Fintype.card V - 3).choose (k-3)) :=
  fun e f h => through_two e f h hk

theorem through_four (e f : Edge V) (h : Disjoint e.val f.val) (hk : 4 ≤ k) :
    ((blocks V k).filter fun Y => e ∈ Y ∧ f ∈ Y).card ≤
      (Fintype.card V - 4).choose (k-4) := by
  have ha : (e.val ∪ f.val).card = 4 := by rw [card_union_of_disjoint h, e.property, f.property]
  have hs : (blocks V k).filter (fun Y => e ∈ Y ∧ f ∈ Y) ⊆
      (supersets (e.val ∪ f.val) k).image clique := by
    intro Y hy
    obtain ⟨hY, h1, h2⟩ := mem_filter.mp hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, union_subset (mem_clique.mp h1)
      (mem_clique.mp h2)⟩, rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [supersets_card _ _ (ha.le.trans hk), ha]

def localBound (n k D L : ℕ) : ℕ :=
  2*D*(n-3).choose (k-3) + L*(n-4).choose (k-4)

theorem near_bound (hk : 4 ≤ k) (P : Finset (Edge V)) (hl : P.card ≤ L)
    (hd : ∀ v, Aux.degree (geometry V k D L p) P v ≤ D) (e : Edge V) :
    (Aux.near (geometry V k D L p) P e).card ≤ localBound (Fintype.card V) k D L := by
  let adj := fun v => P.filter fun f => (geometry V k D L p).incident f v
  let I := (e.val.biUnion adj).erase e
  let J := P.filter fun f => Disjoint e.val f.val
  let A := fun f => (blocks V k).filter fun Y => e ∈ Y ∧ f ∈ Y
  have hi : I.card ≤ 2*D := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    simpa only [e.property] using card_biUnion_le_card_mul e.val adj D (fun v _ => hd v)
  have hj : J.card ≤ L := (card_le_card (filter_subset _ _)).trans hl
  have cover : Aux.near (geometry V k D L p) P e ⊆ I.biUnion A ∪ J.biUnion A := by
    intro Y hY
    obtain ⟨hy,he,f,hf,hne,hfy⟩ := mem_filter.mp hY
    have ha : Y ∈ A f := mem_filter.mpr ⟨hy,he,hfy⟩
    by_cases dis : Disjoint e.val f.val
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,dis⟩,ha⟩)
    · obtain ⟨v,he,hfv⟩ := not_disjoint_iff.mp dis
      exact mem_union_left _ (mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨hne,
        mem_biUnion.mpr ⟨v,he,mem_filter.mpr ⟨hf,hfv⟩⟩⟩,ha⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (card_biUnion_le_card_mul I A _ (fun f hf =>
      through_two e f (mem_erase.mp hf).1 (by omega))).trans (Nat.mul_le_mul_right _ hi)
  · exact (card_biUnion_le_card_mul J A _ (fun f hf =>
      through_four e f (mem_filter.mp hf).2 hk)).trans (Nat.mul_le_mul_right _ hj)

def choices (X : Finset V) (k j : ℕ) : Finset (Finset (Edge V)) :=
  (((univ \ X).powersetCard (k-j)) ×ˢ (X.powersetCard j)).image
    (fun a => clique (a.1 ∪ a.2))

theorem choices_le {X : Finset V} (hx : X.card = k) (j : ℕ) :
    (choices X k j).card ≤ k.choose j * (Fintype.card V - k).choose (k-j) := by
  refine card_image_le.trans ?_
  rw [card_product, card_powersetCard, card_powersetCard, card_sdiff_of_subset
    (subset_univ X), card_univ, hx, mul_comm]

theorem mem_choices (X Z : Finset V) (hz : Z.card = k) :
    clique Z ∈ choices X k (Z ∩ X).card := by
  refine mem_image.mpr ⟨(Z \ X,Z ∩ X), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), ?_⟩,
    mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩⟩, ?_⟩
  · change (Z \ X).card = _
    have := card_sdiff_add_card_inter Z X
    omega
  · exact congrArg clique (sdiff_union_inter _ _)

def overlapBound (n k m : ℕ) : ℝ :=
  ∑ j ∈ Ico 3 k, ((k.choose j * (n-k).choose (k-j) : ℕ) : ℝ) *
    ((2:ℝ)^(j.choose 2) * Aux.price m)

theorem multi_bound {B : Finset (Edge V)} (hb : B ∈ blocks V k) (m : ℕ) :
    ∑ Y ∈ (blocks V k).erase B, Aux.multiple B Y m ≤ overlapBound (Fintype.card V) k m := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hb
  have hx := (mem_powersetCard.mp hX).2
  let w := fun j : ℕ => (2:ℝ)^(j.choose 2) * Aux.price m
  have hw (j) : 0 ≤ w j := by unfold w Aux.price; positivity
  let A := (blocks V k).erase (clique X)
  calc
    _ ≤ ∑ Y ∈ A, ∑ j ∈ Ico 3 k, if Y ∈ choices X k j then w j else 0 := by
      apply sum_le_sum
      intro Y hy
      have hn (j) (_ : j ∈ Ico 3 k) : 0 ≤ if Y ∈ choices X k j then w j else 0 :=
        ite_nonneg (hw j) le_rfl
      unfold Aux.multiple
      split
      · next h =>
        obtain ⟨hne, hY⟩ := mem_erase.mp hy
        obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hY
        have hz := (mem_powersetCard.mp hZ).2
        rw [block_overlap] at h ⊢
        have hlo : 3 ≤ (Z ∩ X).card := by
          by_contra! hh
          have t := Nat.choose_le_choose 2 (show (Z ∩ X).card ≤ 2 by omega)
          rw [Nat.choose_self] at t
          omega
        have hhi : (Z ∩ X).card < k := by
          by_contra! hh
          have hzx := eq_of_subset_of_card_le (inter_subset_left (s₁ := Z) (s₂ := X)) (hz.le.trans hh)
          have hxz := eq_of_subset_of_card_le (inter_subset_right (s₁ := Z) (s₂ := X)) (hx.le.trans hh)
          exact hne (congrArg clique (hzx.symm.trans hxz))
        have hs := single_le_sum hn (mem_Ico.mpr ⟨hlo,hhi⟩)
        rw [if_pos (mem_choices X Z hz)] at hs
        exact hs
      · exact sum_nonneg hn
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hj : A.filter (fun Y => Y ∈ choices X k j) ⊆ choices X k j :=
        fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hj).trans (choices_le hx j))) (hw j)

theorem counts {s : Scale} (hk : 4 ≤ k) (hm : s.m = k.choose 2) (hp : p ≤ 1/3)
    (hl : (localBound (Fintype.card V) k D L : ℝ) * Aux.price s.m ≤ s.ell)
    (hb : 3*s.m*s.ell + overlapBound (Fintype.card V) k s.m ≤ s.eta) :
    Aux.Counts (geometry V k D L p) s (overlapBound (Fintype.card V) k s.m) := by
  refine ⟨fun _ h => (uniform h).trans hm.symm, ?_, hp, ?_, fun _ h => multi_bound h _, hb⟩
  · rw [hm]
    exact le_trans (show 2 ≤ Nat.choose 4 2 by decide) (Nat.choose_le_choose _ hk)
  · intro P hP hd e
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (near_bound (p := p) hk P hP hd e))
      (show 0 ≤ Aux.price s.m by unfold Aux.price; positivity)).trans hl

end
end Round2.Edge
