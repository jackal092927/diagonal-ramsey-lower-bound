module

public import Round2.StepPrice

@[expose] public section

namespace Round2.Params
open Finset Rule
open scoped Classical
noncomputable section
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)} {pin : Set (Data u.E)}
  {R : ℝ} {t : ℕ} {A : Finset (Finset u.E)}

theorem multi_count (b : u.Numeric) (Z : Finset u.E) (L : Finset (Finset u.E))
    (s : L ⊆ u.K.blocks) :
    (L.filter (fun Y => 2 ≤ (Y ∩ Z).card)).card ≤ Z.card^2 * u.d₂ := by
  let D := (Z ×ˢ Z).filter fun i => i.2 ≠ i.1
  let J := fun i : u.E × u.E => u.K.blocks.filter fun Y => i.1 ∈ Y ∧ i.2 ∈ Y
  have sub : L.filter (fun Y => 2 ≤ (Y ∩ Z).card) ⊆ D.biUnion J := by
    intro Y hy
    obtain ⟨a,d⟩ := mem_filter.mp hy
    obtain ⟨x,hx,y,hy,h⟩ := one_lt_card.mp d
    obtain ⟨l,r⟩ := mem_inter.mp hx
    obtain ⟨m,n⟩ := mem_inter.mp hy
    exact mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨r,n⟩,h.symm⟩,
      mem_filter.mpr ⟨s a,l,m⟩⟩
  have size : D.card ≤ Z.card^2 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_product,sq]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul D J u.d₂ (fun i hi =>
    u.codegree b i.1 i.2 (mem_filter.mp hi).2)).trans (Nat.mul_le_mul_right _ size))

def stepCap (m t : ℕ) : ℝ :=
  let D := ((t:ℝ)+1)*m
  (m:ℝ)^100 * 2^t * 2 * (D + D^2 + 1)

theorem stepCap_nn (m t : ℕ) : 0 ≤ stepCap m t := by unfold stepCap; dsimp; positivity

theorem extend_mem {E : Type} [DecidableEq E] {L A : Finset (Finset E)}
    {W Y : Finset E} (h : Y ∈ Rule.extend L W A) :
    Y ∈ L ∧ ¬Disjoint Y (W ∪ spanSet A) :=
  ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2.1⟩

set_option maxHeartbeats 1000000 in
theorem extension_bound (b : u.Numeric) (scenario : u.Scenario U W B pin)
    (hp : 0 ≤ u.p) (growth : (1+u.p)^u.s.m ≤ (u.s.m:ℝ)^100)
    (hr : 1 ≤ R) (load : Edge.loadAt u.n u.k ≤ 1)
    (two : R * (u.d₂ * Aux.price u.s.m) ≤ 1)
    (pinMass : R * Edge.overlapBound u.n u.k u.s.m ≤ 1)
    (a : A ∈ roots (u.available U) W t) :
    ∑ Y ∈ Rule.extend (u.available U) W A, stepPrice u.p R W A Y ≤ stepCap u.s.m t := by
  let Z := W ∪ spanSet A
  let L := Rule.extend (u.available U) W A
  let D := ((t:ℝ)+1)*u.s.m
  have hD : 0 ≤ D := by unfold D; positivity
  let P := Aux.price u.s.m
  have pn : 0 ≤ P := by unfold P Aux.price; positivity
  have rn := zero_le_one.trans hr
  have sub : L ⊆ u.available U := fun _ hy => (extend_mem hy).1
  have s : L ⊆ u.K.blocks := Subset.trans sub (filter_subset _ _)
  have l : L ⊆ u.touching Z := fun Y hy => mem_filter.mpr ⟨s hy,(extend_mem hy).2⟩
  obtain ⟨ha,_,_,n,_⟩ := mem_filter.mp a
  have un : ∀ Y ∈ A, (id Y).card ≤ u.s.m := fun Y hy =>
    ((u.counts b).uniform Y (mem_filter.mp (mem_powerset.mp ha hy)).1).le
  have hd : (Z.card:ℝ) ≤ D := by
    have lim := (card_union_le W (spanSet A)).trans
      (Nat.add_le_add (u.width b scenario) ((card_biUnion_le_card_mul A id u.s.m un).trans
        (Nat.mul_le_mul_right _ n)))
    unfold Z D
    rw [add_mul,one_mul,add_comm]
    exact_mod_cast lim
  have first : ∑ _Y ∈ L, P ≤ D := by
    rw [sum_const,nsmul_eq_mul]
    have lc := (card_le_card l).trans (touch_count b Z)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lc) pn).trans ?_
    rw [Nat.cast_mul,mul_assoc]
    rw [Edge.loadAt,← b.size] at load
    exact (mul_le_of_le_one_right (by positivity) load).trans hd
  have second : (∑ Y ∈ L, if 2 ≤ (Y ∩ Z).card then R * P else 0) ≤ D^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have lc := multi_count b Z L s
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lc) (mul_nonneg rn pn)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_left_comm (u.d₂ : ℝ)]
    exact (mul_le_of_le_one_right (by positivity) two).trans (pow_le_pow_left₀ (by positivity) hd 2)
  have third : ∑ Y ∈ L, R * Aux.multiple W Y u.s.m ≤ 1 := by
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pin_overlap scenario)) rn) pinMass
    apply sum_le_sum_of_subset_of_nonneg sub
    intro Y _ _
    unfold Aux.multiple Aux.price
    split <;> positivity
  refine le_trans (sum_le_sum (fun Y hy => step_price hp hr
    (show 1 ≤ u.s.m from (show 1 ≤ 2 by decide).trans (u.counts b).large)
      ((u.counts b).uniform Y (s hy)) n hy)) ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add first second) third)
    (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right growth (by positivity)) (by norm_num)) (by positivity)

theorem cluster_bound (b : u.Numeric) (scenario : u.Scenario U W B pin)
    (hp : 0 ≤ u.p) (growth : (1+u.p)^u.s.m ≤ (u.s.m:ℝ)^100)
    (hr : 1 ≤ R) (load : Edge.loadAt u.n u.k ≤ 1)
    (two : R * (u.d₂ * Aux.price u.s.m) ≤ 1)
    (pinMass : R * Edge.overlapBound u.n u.k u.s.m ≤ 1) :
    let t := u.tests.H+2*u.tests.M+2
    u.clusterSum U W * R ≤ (1+stepCap u.s.m t)^t :=
  cluster_tilt hp hr (stepCap_nn _ _) (fun Y h => (u.counts b).uniform Y (mem_filter.mp h).1)
    (fun _ => extension_bound b scenario hp growth hr load two pinMass)

end
end Round2.Params
