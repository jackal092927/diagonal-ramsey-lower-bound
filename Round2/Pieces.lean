module

public import Round2.Descendants

@[expose] public section

namespace Round2
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] {P : Test E} {U W : Finset E} {w : Data E}
  {i j k : ℕ} {J : Finset ℕ}

namespace Tree
variable {t : Tree E}

omit [DecidableEq E] in
theorem full_split (hi : i ∈ t.nodes) :
    t.nodes = insert i (t.belowSet (t.children i) ∪ t.above i) := by
  rw [← insert_union,← down_split hi,above,union_sdiff_of_subset (show t.down i ⊆ t.nodes from
    filter_subset _ _)]

namespace Occurs
variable (o : t.Occurs P w U W)
include o

theorem siblings_off (hj : j ∈ t.children i) (a : t.Below j k)
    (hr : k ∈ t.nodes) : ∀ l ∈ (t.children i).erase j, ¬t.Below l k := by
  intro l hl h
  obtain ⟨ne,z⟩ := mem_erase.mp hl
  exact disjoint_left.mp (o.distinct_down (Subset.refl (t.children i)) z hj ne)
    (mem_filter.mpr ⟨hr,h⟩) (mem_filter.mpr ⟨hr,a⟩)

theorem child_off (_hi : i ∈ t.nodes) : ∀ l ∈ t.children i, ¬t.Below l i :=
  fun _ hl h => (o.child_lt hl).not_ge (h.le o)

theorem prod_inside (hi : i ∈ t.nodes) (f : ℕ → ℝ) :
    ∏ j ∈ t.down i, f j = f i * ∏ l ∈ t.children i, ∏ j ∈ t.down l, f j := by
  rw [down_split hi,prod_insert (o.not_child (Subset.refl (t.children i))),belowSet,
    prod_biUnion (o.distinct_down (Subset.refl (t.children i)))]

theorem prod_around (hi : i ∈ t.nodes) (s : J ⊆ t.children i) (f : ℕ → ℝ) :
    ∏ j ∈ insert i (t.belowSet J ∪ t.above i), f j =
      f i * ((∏ l ∈ J, ∏ j ∈ t.down l, f j) * ∏ j ∈ t.above i, f j) := by
  have no : i ∉ t.belowSet J ∪ t.above i := by
    intro h
    exact (mem_union.mp h).elim (o.not_child s) (fun a => (mem_sdiff.mp a).2 (self_down hi))
  have sep : Disjoint (t.belowSet J) (t.above i) := by
    apply disjoint_left.mpr
    intro r h g
    obtain ⟨l,hl,rh⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp g).2 (in_down (s hl) rh)
  rw [prod_insert no,prod_union sep,belowSet,prod_biUnion (o.distinct_down s)]

theorem color_child (hj : j ∈ t.children i) : (!t.color i) = t.color j := by
  obtain ⟨a,b,z⟩ := mem_filter.mp hj
  have h := (o.parent j a b).2.2.2
  rw [z] at h
  exact Bool.not_eq_eq_eq_not.mpr (by cases e : t.color j <;> simp_all)

theorem color_parent (hi : i ∈ t.nodes) (hn : i ≠ 0) : (!t.color i) = t.color (t.parent i) := by
  have h := o.color_child (show i ∈ t.children (t.parent i) from mem_filter.mpr ⟨hi,hn,rfl⟩)
  rw [← h,Bool.not_not]

end Occurs
end Tree

namespace Aux.Marking
variable {d : Marking E}

def side (d : Marking E) (i : ℕ) : Side E := (d.tree.link i,d.stamp (d.tree.down i))
def context (d : Marking E) (i : ℕ) : Above E := (d.via i,d.stamp (d.tree.above i))

theorem side_inj (o : d.tree.Occurs d.test w U W) (s : J ⊆ d.tree.children i) :
    Set.InjOn d.side ↑J := by
  intro a ha b hb eq
  obtain ⟨l,r,_⟩ := mem_filter.mp (s ha)
  obtain ⟨g,h,_⟩ := mem_filter.mp (s hb)
  exact o.links a l r b g h (congrArg Prod.fst eq)

theorem flatten (d : Marking E) (J : Finset ℕ) :
    (J.image d.side).biUnion Prod.snd = d.stamp (d.tree.belowSet J) := by
  ext a
  simp only [mem_biUnion,mem_image,Tree.belowSet,stamp]
  constructor
  · rintro ⟨s,⟨l,hl,rfl⟩,h⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j,⟨l,hl,hj⟩,rfl⟩
  · rintro ⟨j,⟨l,hl,hj⟩,rfl⟩
    exact ⟨_,⟨l,hl,rfl⟩,mem_image_of_mem d.row hj⟩

theorem combine_eq (d : Marking E) (i : ℕ) (C : Finset E) (J : Finset ℕ)
    (h : C ∪ J.image d.tree.link = (d.tree.children i).image d.tree.link) :
    Stamp.combine d.test (d.tree.block i) (d.tree.color i) C (J.image d.side) (d.context i) =
      d.stamp (insert i (d.tree.belowSet J ∪ d.tree.above i)) := by
  have links : (J.image d.side).image Prod.fst = J.image d.tree.link := by rw [image_image]; rfl
  rw [Stamp.combine,links,h,flatten]
  change insert (_, Stamp.conditions d.test (d.tree.group i) (d.tree.color i) (d.via i)) _ = _
  rw [condition_eq]
  simp only [stamp,image_insert,image_union,context,row]

theorem stamp_side (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) :
    Stamp.child d.test (d.tree.block i) (d.tree.color i) (d.tree.link i) (i ∈ d.tagged)
      ((d.tree.children i).image d.side) = d.side i := by
  have links : ((d.tree.children i).image d.side).image Prod.fst =
      (d.tree.children i).image d.tree.link := by rw [image_image]; rfl
  rw [Stamp.child,Stamp.combine,links,empty_union,flatten,union_empty]
  have eq : d.via i = some (d.tree.link i,i ∈ d.tagged) := if_neg hn
  rw [← eq]
  change (_,insert (_,Stamp.conditions d.test (d.tree.group i) (d.tree.color i) (d.via i)) _) = _
  rw [condition_eq,side,Tree.down_split hi]
  simp only [stamp,image_insert,row]

theorem stamp_full (hi : i ∈ d.tree.nodes) :
    Stamp.combine d.test (d.tree.block i) (d.tree.color i) ∅
      ((d.tree.children i).image d.side) (d.context i) = d.signature := by
  rw [combine_eq d _ _ _ (empty_union _),← Tree.full_split hi,signature]

theorem stamp_up (o : d.tree.Occurs d.test w U W) (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) :
    let j := d.tree.parent i
    Stamp.combine d.test (d.tree.block j) (d.tree.color j) {d.tree.link i}
      (((d.tree.children j).erase i).image d.side) (d.context j) = d.stamp (d.tree.above i) := by
  intro j
  have h : i ∈ d.tree.children j := mem_filter.mpr ⟨hi,hn,rfl⟩
  rw [combine_eq d _ _ _ ?_,o.above_split hi hn]
  rw [singleton_union,← image_insert,insert_erase h]

end Aux.Marking
end
end Round2
