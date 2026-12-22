module

public import Round2.Stamps

@[expose] public section

namespace Round2.Tree
open Finset
open scoped Classical
noncomputable section
variable {E : Type} {t : Tree E} {i j k m : ℕ} {J : Finset ℕ}
variable {P : Test E} {U W : Finset E} {w : Data E}

def down (t : Tree E) (i : ℕ) := t.nodes.filter fun j => t.Below i j
def above (t : Tree E) (i : ℕ) := t.nodes \ t.down i
def belowSet (t : Tree E) (J : Finset ℕ) := J.biUnion t.down

theorem below_trans (a : t.Below i j) (b : t.Below j k) : t.Below i k := by
  induction b with
  | top => exact a
  | step hj h0 _ ih => exact .step hj h0 ih

theorem compare (a : t.Below i k) (b : t.Below j k) : t.Below i j ∨ t.Below j i := by
  induction a with
  | top => exact Or.inr b
  | step hx h0 h ih =>
    cases b with
    | top => exact Or.inl (.step hx h0 h)
    | step _ _ p => exact ih p

theorem child_down (a : j ∈ t.children i) : t.Below i j := by
  obtain ⟨m,n,e⟩ := mem_filter.mp a
  exact .step m n (e ▸ Below.top)

theorem first_child (a : t.Below i k) : i = k ∨ ∃ j ∈ t.children i, t.Below j k := by
  induction a with
  | top => exact Or.inl rfl
  | @step j hj h0 h ih =>
    rcases ih with eq | ⟨r,hr,le⟩
    · exact Or.inr ⟨j,mem_filter.mpr ⟨hj,h0,eq.symm⟩,.top⟩
    exact Or.inr ⟨r,hr,.step hj h0 le⟩

theorem self_down (a : i ∈ t.nodes) : i ∈ t.down i := mem_filter.mpr ⟨a,.top⟩

theorem in_down (a : j ∈ t.children i) : t.down j ⊆ t.down i :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,below_trans (child_down a) (mem_filter.mp h).2⟩

theorem down_split (a : i ∈ t.nodes) :
    t.down i = insert i (t.belowSet (t.children i)) := by
  ext k
  rw [mem_insert,belowSet,mem_biUnion,down,mem_filter]
  constructor
  · rintro ⟨hk,r⟩
    rcases first_child r with e | ⟨j,hj,tj⟩
    · exact Or.inl e.symm
    exact Or.inr ⟨j,hj,mem_filter.mpr ⟨hk,tj⟩⟩
  · rintro (rfl | ⟨j,hj,hk⟩)
    · exact ⟨a,.top⟩
    exact mem_filter.mp (in_down hj hk)

variable [DecidableEq E]
namespace Occurs
variable (o : t.Occurs P w U W)
include o

theorem root_down : t.down 0 = t.nodes := by
  refine Subset.antisymm (filter_subset _ _) (fun j hj => mem_filter.mpr ⟨hj,?_⟩)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases eq : j = 0
    · rw [eq]; exact .top
    obtain ⟨a,l,_⟩ := o.parent j hj eq
    exact .step hj eq (ih _ l a)

theorem child_lt (h : j ∈ t.children i) : i < j := by
  obtain ⟨a,b,z⟩ := mem_filter.mp h
  exact z ▸ (o.parent _ a b).2.1

theorem sibling_unique (a : j ∈ t.children i) (b : k ∈ t.children i)
    (r : t.Below j k) : j = k := by
  cases r with
  | top => rfl
  | step _ _ p =>
    have le := p.le o
    rw [(mem_filter.mp b).2.2] at le
    exact ((o.child_lt a).not_ge le).elim

theorem distinct_down (s : J ⊆ t.children i) :
    Set.PairwiseDisjoint ↑J t.down := by
  intro j hj k hk ne
  apply disjoint_left.mpr
  intro r a b
  rcases compare (mem_filter.mp a).2 (mem_filter.mp b).2 with p | p
  · exact ne (o.sibling_unique (s hj) (s hk) p)
  · exact ne (o.sibling_unique (s hk) (s hj) p).symm

theorem not_child (s : J ⊆ t.children i) : i ∉ t.belowSet J := by
  intro h
  obtain ⟨j,hj,p⟩ := mem_biUnion.mp h
  exact (o.child_lt (s hj)).not_ge (Below.le o (mem_filter.mp p).2)

theorem down_lt (hi : i ∈ t.nodes) (a : j ∈ t.children i) : (t.down j).card < (t.down i).card := by
  apply card_lt_card
  refine ⟨in_down a,fun s => ?_⟩
  exact (o.child_lt a).not_ge (Below.le o (mem_filter.mp (s (self_down hi))).2)

theorem above_split (hi : i ∈ t.nodes) (hn : i ≠ 0) :
    t.above i = insert (t.parent i)
      (t.belowSet ((t.children (t.parent i)).erase i) ∪ t.above (t.parent i)) := by
  let p := t.parent i
  have hp := (o.parent i hi hn).1
  have a : i ∈ t.children p := mem_filter.mpr ⟨hi,hn,rfl⟩
  have eq := down_split hp
  have split : t.belowSet (t.children p) =
      t.down i ∪ t.belowSet ((t.children p).erase i) := by
    unfold belowSet
    conv_lhs => rw [← insert_erase a,biUnion_insert]
  change t.down p = insert p (t.belowSet (t.children p)) at eq
  rw [split] at eq
  have sub : t.down p ⊆ t.nodes := filter_subset _ _
  have dis : Disjoint (t.down i) (t.belowSet ((t.children p).erase i)) := by
    apply disjoint_left.mpr
    intro z hz g
    obtain ⟨j,hj,zj⟩ := mem_biUnion.mp g
    obtain ⟨ne,f⟩ := mem_erase.mp hj
    exact disjoint_left.mp (o.distinct_down (Subset.refl (t.children p)) a f ne.symm) hz zj
  have np : p ∉ t.down i := fun h => (o.child_lt a).not_ge (Below.le o (mem_filter.mp h).2)
  change t.nodes \ t.down i = insert p
    (t.belowSet ((t.children p).erase i) ∪ (t.nodes \ t.down p))
  ext z
  have out : z ∈ t.down i → z ∉ t.belowSet ((t.children p).erase i) := fun h =>
    disjoint_left.mp dis h
  have subz := @sub z
  rw [eq,mem_insert,mem_union] at subz
  rw [eq,mem_sdiff,mem_insert,mem_union,mem_sdiff,mem_insert,mem_union]
  by_cases e : z = p
  · subst z
    simp [np,hp,p]
  tauto

end Occurs
end
end Round2.Tree
