module

public import Round2.Graft
public import Round2.Routes

@[expose] public section

namespace Round2.Tree
open Finset
noncomputable section
variable {E : Type} [Fintype E] {X I : Finset E} {a : E → Tree E} {b : Bool}
  {e : E} {i : ℕ} {D : E → Multiset ℕ} {w : Data E}

theorem forest_sum (I : Finset E) (a : E → Tree E) (f : ℕ → ℕ) :
    ∑ i ∈ forest I a, f i = ∑ e ∈ I, ∑ i ∈ (a e).nodes, f (slot e i) := by
  unfold forest
  rw [sum_biUnion]
  · exact sum_congr rfl fun e _ => sum_image (slot_mono e).injective.injOn
  intro e _ x _ ne
  apply disjoint_left.mpr
  intro k h g
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨j,_,eq⟩ := mem_image.mp g
  exact ne (slot_eq.mp eq).1.symm

variable [Nonempty E]
theorem graft_size (s : ∀ e ∈ I, (a e).nodes.card = (D e).card+1) (X : Finset E)
    (b : Bool) (w : Data E) :
    (graft X b I a).nodes.card = (∑ e ∈ I, w.tag e ::ₘ D e).card + 1 := by
  have h := forest_sum I a (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  rw [graft,card_insert_of_notMem (zero_off _ _),h,Multiset.card_sum]
  exact congrArg (· + 1) (sum_congr rfl fun e he => by rw [s e he, Multiset.card_cons])

theorem graft_tags (root : ∀ e ∈ I, 0 ∈ (a e).nodes)
    (tag : ∀ e ∈ I, ∀ j, ((a e).tagged w j).card = (D e).count j) (X : Finset E)
    (b : Bool) (j : ℕ) :
    ((graft X b I a).tagged w j).card = (∑ e ∈ I, w.tag e ::ₘ D e).count j := by
  let t := graft X b I a
  have h : ∀ y : Tree E, (y.tagged w j).card =
      ∑ i ∈ y.nodes, if i ≠ 0 ∧ w.tag (y.link i) = j then 1 else 0 := by
    intro y
    rw [← sum_filter]
    simp [tagged]
  rw [h,Multiset.count_sum']
  change (∑ i ∈ insert 0 (forest I a), if i ≠ 0 ∧ w.tag (t.link i) = j then 1 else 0) = _
  rw [sum_insert (zero_off _ _),if_neg (fun x => x.1 rfl),zero_add,forest_sum]
  refine sum_congr rfl fun e he => ?_
  rw [Multiset.count_cons,← tag e he j,h,← add_sum_erase _ _ (root e he),
    ← add_sum_erase _ (fun i => if i ≠ 0 ∧ w.tag ((a e).link i) = j then 1 else 0) (root e he)]
  simp only [t,graft_link,slot_ne,ne_eq,not_false_eq_true,true_and,if_true,
    not_true_eq_false,false_and,if_false,zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  simp [eq_comm]

variable [DecidableEq E]
theorem graft_group (root : ∀ e ∈ I, 0 ∈ (a e).nodes) :
    (graft X b I a).group 0 = X \ I := by
  rw [group,graft_children root,graft_base,image_image]
  simp [Function.comp_def]

theorem slot_group (he : e ∈ I) :
    (graft X b I a).group (slot e i) = (a e).group i := by
  rw [group,slot_children he,graft_block,image_image,group]
  congr 1
  exact image_congr fun j hj => by simp [(mem_filter.mp hj).2.1]

theorem root_support : X ⊆ (graft X b I a).support :=
  fun _ hv => mem_biUnion.mpr ⟨0,graft_root,hv⟩

theorem slot_support (he : e ∈ I) : (a e).support ⊆ (graft X b I a).support := by
  intro v hv
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨_,graft_mem.mpr ⟨he,hi⟩,by rw [graft_block]; exact h⟩

end
end Round2.Tree
