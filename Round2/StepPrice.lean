module

public import Round2.Tilt

@[expose] public section

namespace Round2.Rule
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] {B L : Finset (Finset E)} {W Y : Finset E}
  {m t : ℕ} {R p : ℝ}

theorem block_price (hp : 0 ≤ p) (hm : 1 ≤ m) (size : Y.card = m) (Z : Finset E) :
    2 * ((1+p)/2)^(Y \ Z).card ≤
      (1+p)^m * (2^(Y ∩ Z).card * Aux.price m) := by
  have count := card_sdiff_add_card_inter Y Z
  rw [size] at count
  have eq : Aux.price m = 2/(2:ℝ)^m := by
    rw [Aux.price,div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),one_mul,
      ← pow_succ',Nat.sub_add_cancel hm]
  rw [eq,div_pow]
  have l := pow_le_pow_right₀ (by linarith : 1 ≤ 1+p) (show (Y \ Z).card ≤ m by omega)
  have r : (2:ℝ)^m = 2^(Y ∩ Z).card * 2^(Y \ Z).card := by
    rw [← pow_add,add_comm,count]
  field_simp
  nlinarith only [mul_le_mul l r.le (by positivity) (by positivity)]

theorem span_inter_le (h : ∀ X ∈ B, (Y ∩ X).card ≤ 1) :
    (Y ∩ spanSet B).card ≤ B.card := by
  have sub : Y ∩ spanSet B ⊆ B.biUnion (fun X => Y ∩ X) := by
    intro e he
    obtain ⟨a,g⟩ := mem_inter.mp he
    obtain ⟨X,x,b⟩ := mem_biUnion.mp g
    exact mem_biUnion.mpr ⟨X,x,mem_inter.mpr ⟨a,b⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul B _ 1 h).trans (by simp))

theorem step_price (hp : 0 ≤ p) (hr : 1 ≤ R) (hm : 1 ≤ m) (size : Y.card = m)
    (n : B.card ≤ t) (z : Y ∈ extend L W B) :
    stepPrice p R W B Y ≤ (1+p)^m * 2^t * 2 *
      (Aux.price m + (if 2 ≤ (Y ∩ (W ∪ spanSet B)).card then R * Aux.price m else 0)
        + R * Aux.multiple W Y m) := by
  let Z := W ∪ spanSet B
  have h := (mem_filter.mp z).2.2.2
  have count : (Y ∩ Z).card ≤ t + (Y ∩ W).card := by
    unfold Z
    rw [inter_union_distrib_left,add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add le_rfl ((span_inter_le h).trans n))
  have nn : 0 ≤ Aux.price m := by unfold Aux.price; positivity
  have r0 := zero_le_one.trans hr
  have cp : (2:ℝ)^(Y ∩ Z).card ≤ 2^t * 2^(Y ∩ W).card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) count
  have pay := (block_price hp hm size Z).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cp nn) (by positivity))
  refine (mul_le_mul_of_nonneg_right pay (zero_le_one.trans (toll_ge hr
    (2 ≤ (Y ∩ Z).card)))).trans ?_
  change _ ≤ (1+p)^m * 2^t * 2 * (Aux.price m +
    (if 2 ≤ (Y ∩ Z).card then R * Aux.price m else 0) + R * Aux.multiple W Y m)
  by_cases g : 2 ≤ (Y ∩ W).card
  · have ge := g.trans (card_le_card (inter_subset_inter (Subset.refl Y)
      (show W ⊆ Z from subset_union_left)))
    rw [toll,if_pos ge,if_pos ge,Aux.multiple,if_pos g]
    have a := mul_nonneg (mul_nonneg r0 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Y ∩ W).card)) nn
    have b : 0 ≤ (1+p)^m * 2^t := by positivity
    nlinarith only [mul_nonneg b a,mul_nonneg b (add_nonneg nn (mul_nonneg r0 nn))]
  · have c : (2:ℝ)^(Y ∩ W).card ≤ 2 := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show (Y ∩ W).card ≤ 1 by omega)
    rw [Aux.multiple,if_neg g,mul_zero,add_zero]
    have b := mul_nonneg (show 0 ≤ (1+p)^m * 2^t by positivity) nn
    unfold toll
    split
    · nlinarith only [b,mul_le_mul_of_nonneg_left c (mul_nonneg b r0)]
    · nlinarith only [mul_le_mul_of_nonneg_left c b]

end
end Round2.Rule
