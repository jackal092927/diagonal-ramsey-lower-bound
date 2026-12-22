module

public import Round2.FreeSubset

@[expose] public section

namespace Round2.Rule
open Finset MeasureTheory ProbabilityTheory Real
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]
  {I W : Finset E} {pin : Set (Data E)} {a : ℝ} {K : Rule E}

def shade (K : Rule E) (I : Finset E) (c : E → Bool) (r : ℕ) :=
  {w | (∀ e ∈ I, K.p < w.weight e → w.color e = c e) ∧ r ≤ (K.free w I).card}

theorem moment (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (hd : Disjoint I W) (h0 : 0 ≤ K.p) (h1 : K.p ≤ 1) (ha : 1 ≤ a)
    (c : E → Bool) (r : ℕ) :
    (cond (draw E n) pin).real (K.shade I c r) ≤
      (a*K.p+(1-K.p)/2)^I.card / a^r := by
  let ν := cond (draw E n) pin
  let C := fun T : Finset E => if r ≤ T.card then cells I T K.p c else ∅
  have sub : K.shade I c r ⊆ ⋃ T ∈ I.powerset, C T := by
    rintro w ⟨col,num⟩
    have t : K.free w I ∈ I.powerset := mem_powerset.mpr (filter_subset _ _)
    refine Set.mem_iUnion₂.mpr ⟨_,t,?_⟩
    rw [show C (K.free w I) = cells I (K.free w I) K.p c from if_pos num]
    intro e he
    dsimp only [cell]
    split
    · rename_i hf
      exact ⟨Set.mem_univ _,(mem_filter.mp hf).2,Set.mem_univ _⟩
    · rename_i no
      have ht : K.p < w.weight e := lt_of_not_ge fun h => no (mem_filter.mpr ⟨he,h⟩)
      exact ⟨col _ he ht,ht,Set.mem_univ _⟩
  have ap : 0 < a := zero_lt_one.trans_le ha
  apply (le_div_iff₀ (pow_pos ap r)).mpr
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono sub (measure_ne_top ν _)).trans
    (measureReal_biUnion_finset_le _ _)) (pow_pos ap r).le).trans ?_
  rw [Finset.sum_mul,← prod_const,Finset.prod_add (fun _ => a*K.p) (fun _ => (1-K.p)/2) I]
  apply sum_le_sum
  intro T hT
  rw [prod_const,prod_const,mul_pow]
  have nneg : 0 ≤ (1-K.p)/2 := by linarith
  unfold C
  split
  · rename_i yes
    have le := off_pin (n := n) hp hl (cells_meas I T K.p c) (cells_local _ _ _ _) hd
    rw [cells_price h0 h1 c (mem_powerset.mp hT)] at le
    refine (mul_le_mul le (pow_le_pow_right₀ ha yes) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · simp only [measureReal_empty,zero_mul]
    positivity

theorem family_price (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (h0 : 0 ≤ K.p) (h1 : K.p ≤ 1) (A : Finset (Finset E)) :
    (cond (draw E n) pin).real {w | ∀ F ∈ A, ∃ b, K.danger w F b} ≤
      2^A.card * ((1+K.p)/2)^(spanSet A \ W).card := by
  let I := spanSet A \ W
  have choices (e : E) (he : e ∈ I) : ∃ F ∈ A, e ∈ F := mem_biUnion.mp (mem_sdiff.mp he).1
  choose! f hf using choices
  let g := fun (b : ↥A → Bool) (e : E) => if h : e ∈ I then b ⟨f e,(hf _ h).1⟩ else false
  have sub : {w | ∀ F ∈ A, ∃ b, K.danger w F b} ⊆
      ⋃ b : ↥A → Bool, K.shade I (g b) 0 := by
    intro w hw
    change ∀ F ∈ A, ∃ b, K.danger w F b at hw
    choose! c hc using hw
    refine Set.mem_iUnion.mpr ⟨fun F => c F.val,?_,Nat.zero_le _⟩
    intro e he ht
    simp only [g,dif_pos he]
    exact hc _ (hf e he).1 _ (hf e he).2 ht
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have each (b : ↥A → Bool) :
      (cond (draw E n) pin).real (K.shade I (g b) 0) ≤ ((1+K.p)/2)^I.card := by
    have h := moment (n := n) hp hl (show Disjoint I W from sdiff_disjoint)
      h0 h1 (le_refl (1:ℝ)) (g b) 0
    rwa [pow_zero,div_one,show 1*K.p+(1-K.p)/2=(1+K.p)/2 by ring] at h
  refine (sum_le_sum fun b _ => each b).trans ?_
  simp [I]

end
end Round2.Rule
