module

public import Round2.MarkedEstimate

@[expose] public section

namespace Round2
open Finset Real
open scoped Classical
noncomputable section

namespace Edge
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

theorem star_le (X : Finset V) (v : V) :
    ((clique X).filter fun e => v ∈ e.val).card ≤ X.card := by
  let S := (clique X).filter fun e => v ∈ e.val
  let f := fun e : Edge V => e.val.erase v
  have inj : Set.InjOn f ↑S := by
    intro e he a ha h
    unfold f at h
    apply Subtype.ext
    rw [← insert_erase (mem_filter.mp he).2,← insert_erase (mem_filter.mp ha).2,h]
  have sub : S.image f ⊆ X.powersetCard 1 := by
    intro Y h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨Subset.trans (erase_subset _ _) (mem_clique.mp a),
      by rw [show f e = _ from rfl,card_erase_of_mem b,e.property]⟩
  change S.card ≤ _
  rw [← card_image_iff.mpr inj]
  simpa using card_le_card sub

theorem outside_le (e : Edge V) (C : Finset V) (hk : 3 ≤ k) :
    ((blocks V k).filter fun Y => ∃ f ∈ Y, e ∈ Y ∧ ∃ c ∈ C, c ∈ f.val ∧ c ∉ e.val).card ≤
      C.card * (Fintype.card V-3).choose (k-3) := by
  let J := fun c => (supersets (insert c e.val) k).image clique
  have sub : ((blocks V k).filter fun Y => ∃ f ∈ Y, e ∈ Y ∧ ∃ c ∈ C, c ∈ f.val ∧ c ∉ e.val)
      ⊆ (C \ e.val).biUnion J := by
    intro Y hy
    obtain ⟨a,f,g,h,c,i,j,l⟩ := mem_filter.mp hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp a
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨i,l⟩,mem_image.mpr ⟨X,mem_filter.mpr
      ⟨hX,insert_subset (mem_clique.mp g j) (mem_clique.mp h)⟩,rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)))
  intro c hc
  have ce : (insert c e.val).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp hc).2,e.property]
  refine card_image_le.trans ?_
  rw [supersets_card _ _ (ce.le.trans hk),ce]

theorem outside_of (e : Edge V) (C : Finset V) (hk : 3 ≤ k)
    (L : Finset (Finset (Edge V))) (h : ∀ Y ∈ L, Y ∈ blocks V k ∧
      ∃ f ∈ Y, e ∈ Y ∧ ∃ c ∈ C, c ∈ f.val ∧ c ∉ e.val) :
    L.card ≤ C.card * (Fintype.card V-3).choose (k-3) :=
  (card_le_card (fun Y hy => mem_filter.mpr (h Y hy))).trans (outside_le e C hk)

end Edge

namespace Params
variable {u : Params} {B : Finset (Aux u.E)} {U : Finset u.E}

def crowded (u : Params) (B : Finset (Aux u.E)) :=
  univ.filter fun v => u.D < 2 * Aux.degree u.K (B.image Aux.pivot) v

theorem crowded_size (u : Params) (B : Finset (Aux u.E)) :
    (u.crowded B).card * (u.D+1) ≤ 4 * (B.image Aux.pivot).card := by
  let P := B.image Aux.pivot
  let C := u.crowded B
  have inc : ∑ v ∈ C, Aux.degree u.K P v ≤ P.card*2 := by
    unfold Aux.degree
    simp only [card_filter]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp)
    intro e _
    rw [← card_filter]
    exact (card_le_card (show C.filter (fun v => u.K.incident e v) ⊆ e.val from
      fun _ h => (mem_filter.mp h).2)).trans e.property.le
  have a : ∑ _ ∈ C, (u.D+1) ≤ ∑ v ∈ C, 2 * Aux.degree u.K P v :=
    sum_le_sum fun _ h => (mem_filter.mp h).2
  rw [sum_const,smul_eq_mul,← mul_sum] at a
  change C.card*(u.D+1) ≤ 4*P.card
  omega

theorem irregular_count (b : u.Numeric)
    (wide : 2*(u.k:ℝ) ≤ (u.s.m:ℝ) * (2/√(u.k:ℝ))) (B : Finset (Aux u.E))
    (U : Finset u.E) (e : u.E) :
    ((u.options U e).filter (fun Y => ¬u.regular B Y)).card ≤ (u.crowded B).card * u.d₂ := by
  unfold d₂
  rw [show (u.n-3).choose (u.k-3) = (Fintype.card (Fin u.n)-3).choose (u.k-3)
    by rw [Fintype.card_fin]]
  apply Edge.outside_of e _ (show 3 ≤ u.k by have := b.large; omega)
  intro Y h
  obtain ⟨a,nr⟩ := mem_filter.mp h
  obtain ⟨g,_,hy⟩ := mem_filter.mp a
  refine ⟨g,?_⟩
  by_contra no
  apply nr
  let J := fun v => Y.filter fun f => v ∈ f.val
  have sub : Y.filter (fun f => ¬Aux.cool u.K B f) ⊆ e.val.biUnion J := by
    intro f hf
    obtain ⟨m,d⟩ := mem_filter.mp hf
    unfold Aux.cool at d
    push Not at d
    obtain ⟨v,hv,le⟩ := d
    by_cases z : v ∈ e.val
    · exact mem_biUnion.mpr ⟨v,z,mem_filter.mpr ⟨m,hv⟩⟩
    exact (no ⟨f,m,hy,v,mem_filter.mpr ⟨mem_univ _,le⟩,hv,z⟩).elim
  have cnt : (e.val.biUnion J).card ≤ 2*u.k := by
    refine (card_biUnion_le_card_mul e.val J u.k ?_).trans (Nat.mul_le_mul_right _ e.property.le)
    intro v _
    obtain ⟨X,hx,rfl⟩ := mem_image.mp g
    exact (Edge.star_le X v).trans (mem_powersetCard.mp hx).2.le
  unfold regular
  rw [(u.counts b).uniform Y g]
  refine le_trans ?_ wide
  exact_mod_cast (card_le_card sub).trans cnt

end Params
end
end Round2
