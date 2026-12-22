module

public import Round2.Discount

@[expose] public section

open Real MeasureTheory intervalIntegral Finset
namespace Round2
noncomputable section

/-- A left Riemann sum with the upper endpoint error paid once. -/
theorem left_sum {u : ℝ} (hu : 0 ≤ u) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range d, C (u * (i / (d:ℝ)))) / d ≤ B u + 1/d := by
  let a := fun i : ℕ => (i:ℝ) / d
  let f := fun y => C (u*y)
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hc : Continuous f := by unfold f; fun_prop
  have i0 : a 0 = 0 := by simp [a]
  have id : a d = 1 := div_self dp.ne'
  have h (i : ℕ) : f (a (i+1)) / d ≤ ∫ y in a i..a (i+1), f y := by
    have hi : a i ≤ a (i+1) := by unfold a; gcongr; omega
    have z := integral_mono_on (μ := volume) hi (f := fun _ => f (a (i+1)))
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun y hy => C_strict.antitone (mul_le_mul_of_nonneg_left hy.2 hu))
    rw [intervalIntegral.integral_const, smul_eq_mul] at z
    have width : a (i+1) - a i = 1 / (d:ℝ) := by unfold a; push_cast; ring
    rw [width,one_div,inv_mul_eq_div] at z
    exact z
  have h1 := sum_le_sum (s := range d) (fun i _ => h i)
  rw [sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _),
    i0,id,← sum_div] at h1
  have ht := sum_range_sub' (fun i => f (a i)) d
  rw [sum_sub_distrib,i0,id] at ht
  have h2 : f 0 = 1 := by simp [f]
  have h3 : 0 < f 1 := C_pos _
  have hl : (∑ i ∈ range d, f (a i)) ≤ (∑ i ∈ range d, f (a (i+1))) + 1 := by
    linarith only [ht,h2,h3]
  exact (div_le_div_of_nonneg_right hl dp.le).trans (by
    rw [add_div]
    exact add_le_add h1 le_rfl)

def earlier {I : Type} (A : Finset I) (rank : I → ℕ) (i : I) :=
  (A.filter fun j => rank j < rank i).card

theorem earlier_strict {I : Type} (A : Finset I) (rank : I → ℕ) {i j : I} (hi : i ∈ A)
    (h : rank i < rank j) : earlier A rank i < earlier A rank j := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,h⟩))).2

theorem rank_discount {I : Type} (A : Finset I) (rank : I → ℕ)
    (inj : Function.Injective rank) {u : ℝ} (hu : 0 ≤ u) {d : ℕ}
    (hd : 0 < d) (hA : A.card ≤ d) :
    (∑ i ∈ A, C (u * (earlier A rank i / (d:ℝ)))) / d ≤ B u + 1/d := by
  have he : Set.InjOn (earlier A rank) ↑A := by
    intro i hi j hj eq
    apply inj
    rcases lt_trichotomy (rank i) (rank j) with h|h|h
    · exact (ne_of_lt (earlier_strict A rank hi h) eq).elim
    · exact h
    · exact (ne_of_lt (earlier_strict A rank hj h) eq.symm).elim
  have sub : A.image (earlier A rank) ⊆ range d := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply mem_range.mpr
    refine (card_lt_card (show (A.filter fun j => rank j < rank i) ⊂ A from
      ⟨filter_subset _ _,?_⟩)).trans_le hA
    intro hs
    exact lt_irrefl _ (mem_filter.mp (hs hi)).2
  refine le_trans ?_ (left_sum hu hd)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => C (u * (i / (d:ℝ))))
    sub (fun _ _ _ => (C_pos _).le)
  rwa [sum_image he] at h

end
end Round2
