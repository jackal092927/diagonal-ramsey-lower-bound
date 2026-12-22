module

public import Round2.TreeTerm

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
namespace Round2
noncomputable section
variable {E : Type} [DecidableEq E] {t : Tree E} {P : Test E}
  {w : Data E} {U W I J : Finset E} {i j : ℕ}

namespace Tree.Occurs

theorem separate (o : t.Occurs P w U W) (a : i ∈ t.nodes) (b : j ∈ t.nodes)
    (ne : i ≠ j) : Disjoint (t.group i) (t.group j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hx
  obtain ⟨hj,nj⟩ := mem_sdiff.mp hy
  rcases o.meet i a j b ne x hi hj with ⟨hn,hp,he⟩ | ⟨hn,hp,he⟩
  · exact nj (mem_image.mpr ⟨i,mem_filter.mpr ⟨a,hn,hp⟩,he⟩)
  · exact ni (mem_image.mpr ⟨j,mem_filter.mpr ⟨b,hn,hp⟩,he⟩)

theorem partition (o : t.Occurs P w U W) : t.nodes.biUnion t.group = t.support := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp hx).1⟩
  · intro h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    by_cases a : x ∈ (t.children i).image t.link
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      obtain ⟨b,n,_⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨j,b,(o.entry _ b n).1⟩
    · exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,a⟩⟩

theorem group_card (o : t.Occurs P w U W) (_hi : i ∈ t.nodes) :
    (t.group i).card + (t.children i).card = (t.block i).card := by
  have a : (t.children i).image t.link ⊆ t.block i := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨b,n,e⟩ := mem_filter.mp hj
    rw [← e]
    exact (o.parent _ b n).2.2.1
  have b : Set.InjOn t.link ↑(t.children i) := by
    intro j hj k hk
    obtain ⟨a1,n1,_⟩ := mem_filter.mp hj
    obtain ⟨a2,n2,_⟩ := mem_filter.mp hk
    exact o.links _ a1 n1 _ a2 n2
  rw [group,card_sdiff_of_subset a,← card_image_iff.mpr b]
  exact Nat.sub_add_cancel (card_le_card a)

theorem arity_total (o : t.Occurs P w U W) :
    (∑ i ∈ t.nodes, (t.children i).card) + 1 = t.nodes.card := by
  have dis : Set.PairwiseDisjoint ↑t.nodes t.children := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x a b
    exact ne ((mem_filter.mp a).2.2.symm.trans (mem_filter.mp b).2.2)
  have eq : t.nodes.biUnion t.children = t.nodes.erase 0 := by
    ext j
    rw [mem_biUnion,mem_erase]
    constructor
    · rintro ⟨_,_,h⟩
      exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩
    · rintro ⟨hn,hj⟩
      exact ⟨_,(o.parent _ hj hn).1,mem_filter.mpr ⟨hj,hn,rfl⟩⟩
  rw [← card_biUnion dis,eq,card_erase_add_one o.root]

theorem support_card (o : t.Occurs P w U W) {m : ℕ}
    (unif : ∀ i ∈ t.nodes, (t.block i).card = m) (hm : 1 ≤ m) :
    t.support.card = t.nodes.card * (m-1) + 1 := by
  have hs : Set.PairwiseDisjoint ↑t.nodes t.group := fun _ a _ b => o.separate a b
  rw [← o.partition,card_biUnion hs]
  have h := sum_congr (s₂ := t.nodes) (f := fun i => (t.group i).card + (t.children i).card)
    (g := fun _ => m) rfl (fun i hi => (o.group_card hi).trans (unif i hi))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  rw [show t.nodes.card * m = t.nodes.card * (m-1) + t.nodes.card by
    rw [← mul_one t.nodes.card] at *; nlinarith [Nat.sub_add_cancel hm]] at h
  have := o.arity_total
  omega

end Tree.Occurs

variable [Fintype E] {n : ℕ} [NeZero n]

def Depends (I : Finset E) (f : Data E → ℝ) :=
  ∀ ⦃x y⦄, Agree I x y → f x = f y

theorem integral_disjoint {f g : Data E → ℝ} (hd : Disjoint I J)
    (hf : Measurable f) (hg : Measurable g) (a : Depends I f) (b : Depends J g) :
    (∫ w, f w * g w ∂draw E n) =
      (∫ w, f w ∂draw E n) * ∫ w, g w ∂draw E n := by
  have h := integral_map (μ := (draw E n).prod (draw E n)) (merge_meas I).aemeasurable
    (hf.mul hg).aestronglyMeasurable
  rw [splice_preserves] at h
  simp only [Pi.mul_apply] at h
  rw [h,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  have hy : Agree J (merge I p) p.2 := by
    intro e he
    have ne := disjoint_left.mp hd.symm he
    simp [merge,splice,ne]
  exact congrArg₂ (· * ·) (a (show Agree I (merge I p) p.1 from splice_in)) (b hy)

theorem integral_groups {ι : Type} (A : Finset ι) (S : ι → Finset E)
    (f : ι → Data E → ℝ) (pair : Set.PairwiseDisjoint ↑A S)
    (hf : ∀ i ∈ A, Measurable (f i)) (loc : ∀ i ∈ A, Depends (S i) (f i)) :
    (∫ w, ∏ i ∈ A, f i w ∂draw E n) = ∏ i ∈ A, ∫ w, f i w ∂draw E n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hd : Disjoint (S i) (A.biUnion S) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (pair (mem_insert_self _ _) (mem_insert_of_mem hj)
        (fun eq => hi (eq.symm ▸ hj))) hx hx'
    have hm := fun j (hj : j ∈ A) => hf j (mem_insert_of_mem hj)
    have hl : Depends (A.biUnion S) (fun w => ∏ j ∈ A, f j w) := by
      intro w z a
      exact prod_congr rfl fun j hj => loc j (mem_insert_of_mem hj)
        (fun x hx => a _ (mem_biUnion.mpr ⟨j,hj,hx⟩))
    simp only [prod_insert hi]
    rw [integral_disjoint hd (hf i (mem_insert_self _ _)) (A.measurable_prod hm)
      (loc i (mem_insert_self _ _)) hl,ih (fun _ ha _ hb => pair (mem_insert_of_mem ha) (mem_insert_of_mem hb))
        hm (fun j hj => loc j (mem_insert_of_mem hj))]

end
end Round2
