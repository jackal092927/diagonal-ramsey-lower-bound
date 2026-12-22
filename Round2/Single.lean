module

public import Round2.Moment

@[expose] public section

namespace Round2.Rule
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]
  {S W : Finset E} {pin : Set (Data E)} {K : Rule E}

/-- Following a hit at just one exposed position we can lose at most one
free variable. Use a factor of four for each remaining free variable. -/
theorem many_single (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (h0 : 0 ≤ K.p) (h1 : K.p ≤ 1) (hit : (S ∩ W).card = 1) :
    (cond (draw E n) pin).real {w | K.Many S w} ≤
      8 * Aux.price S.card * ((1+7*K.p)^S.card / 4^K.f) := by
  let I := S \ W
  let C := fun b : Bool => K.shade I (fun _ => b) (K.f-1)
  have sub : {w | K.Many S w} ⊆ ⋃ b, C b := by
    rintro w ⟨_,⟨b,hb⟩,le⟩
    refine Set.mem_iUnion.mpr ⟨b,fun e he => hb e (mem_sdiff.mp he).1,?_⟩
    have cut : (K.free w S) \ W ⊆ K.free w I := by
      intro e he
      obtain ⟨a,b'⟩ := mem_sdiff.mp he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp a).1,b'⟩,(mem_filter.mp a).2⟩
    have lim := card_le_card (inter_subset_inter (show K.free w S ⊆ S from filter_subset _ _)
      (Subset.refl W))
    have := card_sdiff_add_card_inter (K.free w S) W
    have := card_le_card cut
    omega
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (sum_le_sum fun b _ => moment (n := n) hp hl
    (show Disjoint I W from sdiff_disjoint) h0 h1 (by norm_num : (1:ℝ) ≤ 4)
      (fun _ => b) (K.f-1)).trans ?_
  have eq : I.card = S.card - 1 := by
    have := card_sdiff_add_card_inter S W
    unfold I
    omega
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    show 4*K.p+(1-K.p)/2=(1/2)*(1+7*K.p) by ring,mul_pow,eq,Aux.price]
  have hb : 1 ≤ 1+7*K.p := by linarith
  have l := pow_le_pow_right₀ hb (Nat.sub_le S.card 1)
  have r : (4:ℝ)^K.f ≤ 4*4^(K.f-1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  field_simp
  nlinarith only [mul_le_mul l r (by positivity) (by positivity)]

/-- With two or more hits the single-block cost is bounded just by danger. -/
theorem many_multiple (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (h0 : 0 ≤ K.p) (h1 : K.p ≤ 1) (hit : 2 ≤ (S ∩ W).card)
    {X : Finset E} (sub : W ⊆ X) :
    (cond (draw E n) pin).real {w | K.Many S w} ≤
      (1+K.p)^S.card * Aux.multiple X S S.card := by
  have le := family_price (n := n) hp hl h0 h1 {S}
  simp only [mem_singleton,forall_eq,card_singleton,pow_one,spanSet,singleton_biUnion,id_eq] at le
  refine (measureReal_mono (show {w | K.Many S w} ⊆ {w | ∃ b, K.danger w S b}
    from fun _ h => h.2.1) (measure_ne_top _ _)).trans (le.trans ?_)
  have incl := card_le_card (inter_subset_inter (Subset.refl S) sub)
  have count := card_sdiff_add_card_inter S W
  have eq : Aux.price S.card = 2/(2:ℝ)^S.card := by
    rw [Aux.price,div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),one_mul,
      ← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [Aux.multiple,if_pos (hit.trans incl),eq,div_pow]
  have h : 1 ≤ 1+K.p := by linarith
  have l := pow_le_pow_right₀ h (card_le_card (sdiff_subset (s := S) (t := W)))
  have r : (2:ℝ)^S.card ≤ 2^(S ∩ X).card * 2^(S \ W).card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  field_simp
  nlinarith only [mul_le_mul l r (by positivity) (by positivity)]

end
end Round2.Rule
