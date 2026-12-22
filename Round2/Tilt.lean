module

public import Round2.Growing

@[expose] public section

namespace Round2.Rule
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] {B L : Finset (Finset E)} {W Y : Finset E}
  {m n t : ℕ} {R p K : ℝ}

def toll (R : ℝ) (P : Prop) : ℝ := if P then R else 1

theorem toll_ge (hr : 1 ≤ R) (P : Prop) : 1 ≤ toll R P := by
  unfold toll
  split <;> first | assumption | exact le_rfl

theorem toll_mul (hr : 1 ≤ R) {P Q S : Prop} (h : P → Q ∨ S) :
    toll R P ≤ toll R Q * toll R S := by
  have a := toll_ge hr Q
  have b := toll_ge hr S
  by_cases hp : P
  · rw [toll,if_pos hp]
    rcases h hp with hq | hs
    · have eq : toll R Q = R := if_pos hq
      rw [eq]
      exact le_mul_of_one_le_right (zero_le_one.trans hr) b
    · rw [show toll R S = R from if_pos hs]
      exact le_mul_of_one_le_left (zero_le_one.trans hr) a
  · rw [toll,if_neg hp]
    exact one_le_mul_of_one_le_of_one_le a b

def tilted (p R : ℝ) (m : ℕ) (W : Finset E) (B : Finset (Finset E)) :=
  weight p W B * toll R ((spanSet B \ W).card < B.card * (m-1))

def stepPrice (p R : ℝ) (W : Finset E) (B : Finset (Finset E)) (Y : Finset E) :=
  2 * ((1+p)/2)^(Y \ (W ∪ spanSet B)).card * toll R (2 ≤ (Y ∩ (W ∪ spanSet B)).card)

theorem tilted_nn (hp : 0 ≤ p) (hr : 1 ≤ R) (m : ℕ) (W : Finset E) (B : Finset (Finset E)) :
    0 ≤ tilted p R m W B :=
  mul_nonneg (by unfold weight; positivity) (zero_le_one.trans (toll_ge hr _))

theorem step_nn (hp : 0 ≤ p) (hr : 1 ≤ R) (W : Finset E) (B : Finset (Finset E)) (Y : Finset E) :
    0 ≤ stepPrice p R W B Y :=
  mul_nonneg (by positivity) (zero_le_one.trans (toll_ge hr _))

theorem off_insert (W Y : Finset E) (B : Finset (Finset E)) :
    (spanSet (insert Y B) \ W).card =
      (spanSet B \ W).card + (Y \ (W ∪ spanSet B)).card := by
  have eq : spanSet (insert Y B) \ W = (spanSet B \ W) ∪ (Y \ (W ∪ spanSet B)) := by
    ext e
    simp only [span_add,mem_union,mem_sdiff]
    tauto
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_union_right _ (mem_sdiff.mp h).1)

theorem tilted_insert (hp : 0 ≤ p) (hr : 1 ≤ R) (notin : Y ∉ B) (size : Y.card = m) :
    tilted p R m W (insert Y B) ≤ tilted p R m W B * stepPrice p R W B Y := by
  rw [tilted,tilted,stepPrice,mul_mul_mul_comm (weight _ _ B)]
  refine mul_le_mul ?_ (toll_mul hr ?_) (zero_le_one.trans (toll_ge hr _))
    (by unfold weight; positivity)
  · unfold weight
    rw [off_insert,card_insert_of_notMem notin,pow_succ,pow_add]
    exact le_of_eq (by ring)
  · rw [off_insert,card_insert_of_notMem notin,add_mul,one_mul]
    have := card_sdiff_add_card_inter Y (W ∪ spanSet B)
    omega

@[simp] theorem tilted_empty (p R : ℝ) (m : ℕ) (W : Finset E) :
    tilted p R m W ∅ = 1 := by simp [tilted,weight,spanSet,toll]

/-- One large factor is paid only if the final family loses a new position.
The product of step prices dominates this tilted sum for any valid ordering. -/
theorem growing_sum (hp : 0 ≤ p) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (unif : ∀ Y ∈ L, Y.card = m)
    (step : ∀ B ∈ roots L W t, ∑ Y ∈ extend L W B, stepPrice p R W B Y ≤ K)
    (hn : n ≤ t) :
    ∑ A ∈ roots L W n, tilted p R m W A ≤ (1+K)^n := by
  induction n with
  | zero =>
    have eq : roots L W 0 = {∅} := by
      ext A
      rw [mem_singleton]
      exact ⟨fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp h).2.2.2.1),
        fun h => h ▸ empty_roots L W 0⟩
    rw [eq,sum_singleton,tilted_empty,pow_zero]
  | succ n ih =>
    have nn : n ≤ t := by omega
    rw [← add_sum_erase _ _ (empty_roots L W (n+1)),tilted_empty]
    have s := sum_cover ((roots L W (n+1)).erase ∅) (roots L W n) (extend L W)
      (tilted p R m W) (fun B Y => tilted p R m W B * stepPrice p R W B Y)
      (fun B Y => insert Y B)
      (fun _ _ _ _ => mul_nonneg (tilted_nn hp hr _ _ _) (step_nn hp hr _ _ _))
      (by
        intro A ha
        obtain ⟨B,hb,Y,hy,eq⟩ := peel_root (mem_erase.mp ha).2 (mem_erase.mp ha).1
        obtain ⟨g,yb,_⟩ := mem_filter.mp hy
        exact ⟨B,hb,Y,hy,eq,eq ▸ tilted_insert hp hr yb (unif _ g)⟩)
    have bound : ∑ B ∈ roots L W n, ∑ Y ∈ extend L W B,
        tilted p R m W B * stepPrice p R W B Y ≤ (1+K)^n*K := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih nn) hk)
      rw [sum_mul]
      apply sum_le_sum
      intro B hb
      rw [← mul_sum]
      obtain ⟨a,j,l,r,z⟩ := mem_filter.mp hb
      exact mul_le_mul_of_nonneg_left (step B (mem_filter.mpr ⟨a,j,l,r.trans nn,z⟩))
        (tilted_nn hp hr _ _ _)
    rw [pow_succ,mul_add,mul_one]
    exact add_le_add (one_le_pow₀ (by linarith)) (s.trans bound)

theorem cluster_tilt (hp : 0 ≤ p) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (unif : ∀ Y ∈ L, Y.card = m)
    (step : ∀ B ∈ roots L W t, ∑ Y ∈ extend L W B, stepPrice p R W B Y ≤ K) :
    (∑ A ∈ clusters L W m t, weight p W A) * R ≤ (1+K)^t := by
  rw [sum_mul]
  refine le_trans ?_ (growing_sum hp hr hk unif step le_rfl)
  have sub : clusters L W m t ⊆ roots L W t := fun _ ha => (deficit ha unif).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => tilted_nn hp hr _ _ _))
  apply sum_le_sum
  intro A ha
  rw [tilted,toll,if_pos (deficit ha unif).2]

end
end Round2.Rule
