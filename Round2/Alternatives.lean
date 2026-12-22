module

public import Round2.Auxiliary

@[expose] public section
namespace Round2
open Finset
open scoped Classical
noncomputable section
namespace Aux

variable {E V : Type} [DecidableEq E] {t : Tree E} {m r : ℕ}
    {U W Y : Finset E} {w y z : Data E} {P : Test E} {B : Finset (Aux E)}
    {K : Geometry E V}

def offer (y : Data E) (e : E) (Y : Finset E) : Aux E :=
  ⟨Y, e, y.color e, y.weight e⟩

def pool (K : Geometry E V) (B : Finset (Aux E)) (t : Tree E) (m : ℕ)
    (P : Test E) (U W : Finset E) (y : Data E) :=
  t.nodes.biUnion fun i =>
    (K.blocks.filter fun Y => cool K B (t.link i) ∧ t.Candidate P y U W m i Y).image
      (offer y (t.link i))

theorem mem_pool {a : Aux E} : a ∈ pool K B t m P U W y ↔
    ∃ i Y, Y ∈ K.blocks ∧ cool K B (t.link i) ∧
      t.Candidate P y U W m i Y ∧ a = offer y (t.link i) Y := by
  constructor
  · intro ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    obtain ⟨Y, hY, e⟩ := mem_image.mp hi
    obtain ⟨hb, hc, h⟩ := mem_filter.mp hY
    exact ⟨i, Y, hb, hc, h, e.symm⟩
  · rintro ⟨i, Y, hb, hc, h, rfl⟩
    exact mem_biUnion.mpr ⟨i, h.node, mem_image_of_mem _ (mem_filter.mpr ⟨hb, hc, h⟩)⟩

theorem pool_unique {a b : Aux E} (ha : a ∈ pool K B t m P U W y)
    (hb : b ∈ pool K B t m P U W y) (he : a.block = b.block) : a = b := by
  obtain ⟨i, Y, _, _, hi, rfl⟩ := mem_pool.mp ha
  obtain ⟨j, Z, _, _, hj, rfl⟩ := mem_pool.mp hb
  change Y = Z at he
  subst Z
  have hl := singleton_injective (hi.overlap.symm.trans hj.overlap)
  rw [hl]

theorem pool_pivots :
    (pool K B t m P U W y).image pivot ⊆ t.nodes.image t.link := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨i, Y, _, _, h, rfl⟩ := mem_pool.mp ha
  exact mem_image_of_mem _ h.node

theorem pool_valid (old : Valid K U B) (o : t.Occurs P y U W)
    (hp : P.p = K.p) (nonneg : ∀ v, 0 ≤ y.weight v)
    (room : (B.image pivot).card + P.limit ≤ K.countCap)
    (space : 2*P.limit ≤ K.degreeCap) :
    Valid K (U \ (t.support ∪ W))
      (retain supp (U \ (t.support ∪ W)) B ∪ pool K B t m P U W y) := by
  have hc := (card_le_card (pool_pivots (K := K) (B := B) (t := t) (m := m)
    (P := P) (U := U) (W := W) (y := y))).trans (card_image_le.trans o.size)
  refine enlarge old ?_ ?_ (fun _ ha _ hb => pool_unique ha hb) (by omega) (by omega) ?_
  · intro a ha
    obtain ⟨i,Y,hb,_,h,rfl⟩ := mem_pool.mp ha
    have hl := (o.entry i h.node h.nonroot)
    have hm := mem_biUnion.mpr ⟨i,h.node,(mem_sdiff.mp hl.1).1⟩
    exact ⟨hb, h.pivot, fun hw => (mem_sdiff.mp hw).2 (mem_union_left _ hm),
      h.fresh, nonneg _, hl.2.1.trans hp.le⟩
  · intro a ha
    obtain ⟨i,Y,_,_,h,rfl⟩ := mem_pool.mp ha
    exact h.inside
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨i,Y,_,hc,_,rfl⟩ := mem_pool.mp ha
    exact hc

/-- The concrete enlarged family from (A). The winning event is on the left,
the fresh joint event on the right. The initial colour and threshold for each
offer come from the exposed assignment y. -/
theorem inclusion_pool {G : Finset E → Set (Data E)}
    (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W) (loc : ∀ U, Local U (fun w => w ∈ G U))
    (mark : t.Marked m W)
    (h : splice (t.support ∪ W) y z ∈ joint (system K) G (U \ W) (retain supp (U \ W) B))
    (sel : t.Selected P (splice (t.support ∪ W) y z) U W) :
    t.Occurs P y U W ∧ z ∈ joint (system K) G (U \ (t.support ∪ W))
      (retain supp (U \ (t.support ∪ W)) B ∪ pool K B t m P U W y) := by
  have ha := Tree.inclusion_A (fun X w => w ∈ joint (system K) G X (retain supp X B))
    (fun _ _ sub _ hw => joint_restrict (K := K) her B sub hw) (fun X => joint_local (K := K) loc X B)
    (cool K B) mark h sel
  refine ⟨ha.1, ha.2.1.1, ?_⟩
  intro a ha'
  rcases mem_union.mp ha' with hb | hn
  · exact ha.2.1.2 a hb
  obtain ⟨i,Y,_,hc,hc',rfl⟩ := mem_pool.mp hn
  exact ha.2.2 i Y hc hc'

end Aux
end
end Round2
