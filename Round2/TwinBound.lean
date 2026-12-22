module

public import Round2.TwinGeometry
public import Round2.TwinScalar

@[expose] public section

namespace Round2.Edge
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ} {X F : Finset V}

def twinOptions (X F : Finset V) (k j b : ℕ) := options X F k j b ∪ options F X k j b

def optionWeight (k j b : ℕ) : ℝ :=
  (2:ℝ)^(j.choose 2) * Aux.price (k.choose 2) / 2^(b^2)

def twinCap (k : ℕ) := ((k:ℝ)+1) * (((k:ℝ)+1) * (4*(k:ℝ)^2 * squareCap k))

theorem twin_option (X F : Finset V) {Z : Finset V} (hz : Z.card = k)
    (three : 3 ≤ (Z ∩ (X ∪ F)).card) :
    ∃ j ∈ Icc 3 k, ∃ b ∈ range (j+1),
      clique Z ∈ twinOptions X F k j b ∧
      2^(clique Z ∩ (clique X ∪ clique F)).card * Aux.price (k.choose 2) ≤
        optionWeight k j b := by
  let j := (Z ∩ (X ∪ F)).card
  let a := (Z ∩ (X \ F)).card
  let d := (Z ∩ (F \ X)).card
  have le : j ≤ k := (card_le_card inter_subset_left).trans hz.le
  have h : min a d ≤ j := (min_le_left a d).trans (card_le_card (inter_subset_inter
    (Subset.refl Z) (Subset.trans sdiff_subset subset_union_left)))
  refine ⟨j,mem_Icc.mpr ⟨three,le⟩,min a d,mem_range.mpr (by omega),?_,?_⟩
  · rcases le_total a d with l | l
    · rw [min_eq_left l]
      exact mem_union_left _ (options_mem X F hz)
    · rw [min_eq_right l]
      have w := options_mem F X hz
      rw [union_comm F X] at w
      exact mem_union_right _ w
  · have m : (min a d)^2 ≤ a*d := by
      rw [sq]
      exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    have g : (clique Z ∩ (clique X ∪ clique F)).card + a*d = j.choose 2 := missing_cross X F Z
    have nn : 0 ≤ Aux.price (k.choose 2) := by unfold Aux.price; positivity
    rw [optionWeight,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) nn

theorem twin_count (hx : X.card = k) (hf : F.card = k)
    (A : Finset (Finset (Edge V))) (j b : ℕ) :
    (∑ Y ∈ A, if Y ∈ twinOptions X F k j b then optionWeight k j b else 0) ≤
      2*optionTerm (Fintype.card V) k j b := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (options_count hx hf j b)
    (options_count hf hx j b))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have sub : A.filter (fun Y => Y ∈ twinOptions X F k j b) ⊆ twinOptions X F k j b :=
    fun _ h => (mem_filter.mp h).2
  have n : 0 ≤ optionWeight k j b := by unfold optionWeight Aux.price; positivity
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans h)) n).trans ?_
  rw [Nat.cast_add]
  unfold optionTerm optionWeight
  exact le_of_eq (by ring)

set_option maxHeartbeats 900000 in
/-- Estimate (2), in edge-price units. The set A can be the full collection
of k-cliques using at least three vertices from the union of X and F. -/
theorem twin_bound (hx : X.card = k) (hf : F.card = k)
    (hk : k ≤ Fintype.card V)
    (lo : power k ^ 2 ≤ (Fintype.card V:ℝ))
    (hi : (Fintype.card V:ℝ) ≤ (k:ℝ)^2 * power k ^ 2)
    (hl : loadAt (Fintype.card V) k ≤ 1) (hs : small k ≤ 1)
    (A : Finset (Finset (Edge V))) (old : ∀ Y ∈ A, ∃ Z : Finset V,
      Z.card = k ∧ Y = clique Z ∧ 3 ≤ (Z ∩ (X ∪ F)).card) :
    ∑ Y ∈ A, 2^(Y ∩ (clique X ∪ clique F)).card * Aux.price (k.choose 2) ≤ twinCap k := by
  let u := fun Y j b => if Y ∈ twinOptions X F k j b then optionWeight k j b else 0
  have nn (Y j b) : 0 ≤ u Y j b := by unfold u optionWeight Aux.price; split <;> positivity
  have base : 0 ≤ 4*(k:ℝ)^2 * squareCap k := by unfold squareCap; positivity
  refine le_trans (b := ∑ Y ∈ A, ∑ j ∈ Icc 3 k, ∑ b ∈ range (j+1), u Y j b) ?_ ?_
  · apply sum_le_sum
    intro Y hy
    obtain ⟨Z,hz,rfl,three⟩ := old Y hy
    obtain ⟨j,hj,b,hb,a,le⟩ := twin_option X F hz three
    refine le.trans (le_trans ?_ (single_le_sum (f := fun j =>
      ∑ b ∈ range (j+1), u (clique Z) j b) (fun _ _ => sum_nonneg fun _ _ => nn _ _ _) hj))
    exact le_trans (by simp [u,a] : optionWeight k j b ≤ u (clique Z) j b)
      (single_le_sum (f := u (clique Z) j) (fun _ _ => nn _ _ _) hb)
  · rw [sum_comm]
    have cnt : ((Icc 3 k).card:ℝ) ≤ (k:ℝ)+1 := by
      rw [Nat.card_Icc]
      exact_mod_cast (Nat.sub_le (k+1) 3)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cnt
      (show 0 ≤ ((k:ℝ)+1) * (4*(k:ℝ)^2*squareCap k) from mul_nonneg (by positivity) base))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,le⟩ := mem_Icc.mp hj
    rw [sum_comm]
    have cnt' : ((range (j+1)).card:ℝ) ≤ (k:ℝ)+1 := by
      rw [card_range]
      exact_mod_cast Nat.add_le_add_right le 1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cnt' base)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    have d := mem_range.mp hb
    refine (twin_count hx hf A j b).trans ?_
    linarith only [option_le hj le hk lo hi hl hs b (by omega)]

end
end Round2.Edge
