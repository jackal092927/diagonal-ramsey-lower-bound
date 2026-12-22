module

public import Round2.Fees

@[expose] public section

namespace Round2.Catalog
open Finset Packet Real
open scoped Classical
noncomputable section
theorem forest_pay_inst {I α : Type} [dec : DecidableEq α] {A : Packet α} {full : Bool}
    (s : Finset I) (f : I → α) (w : I → ℝ)
    (inj : Set.InjOn f ↑s) (hn : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, A.Pays (f i) (w i)) (hf : full = true ∨ s.Nonempty) :
    (A.forest full).Pays (s.image f) (∏ i ∈ s, w i) := by
  have e : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [e]
  exact forest_pay s f w inj hn h hf

def merge {E : Type} (a b : Finset (Side E)) := a ∪ b

theorem merge_image {E : Type} [DecidableEq E] (f : ℕ → Side E) (L M : Finset ℕ) :
    merge (L.image f) (M.image f) = (L ∪ M).image f := by
  ext a
  simp only [merge,mem_union,image_union]

variable {E : Type} [DecidableEq E] {d : Aux.Marking E} {T : Catalog E}
  {J : Finset ℕ} {w : ℕ → ℝ}

def part (T : Catalog E) (Q : Prop) := if Q then T.clean else T.dirty

def Covers (T : Catalog E) (d : Aux.Marking E) (w : ℕ → ℝ) (J : Finset ℕ) :=
  ∀ i ∈ J, (T.part (d.clearAt i)).Pays (d.side i) (w i)

theorem all_pay (h : T.Covers d w J) (inj : Set.InjOn d.side ↑J)
    (n : ∀ i, 0 ≤ w i) :
    (T.all.forest true).Pays (J.image d.side) (∏ i ∈ J, w i) := by
  refine forest_pay_inst J d.side w inj (fun i _ => n i) ?_ (Or.inl rfl)
  intro i hi
  have a := h i hi
  unfold part at a
  split at a
  · exact a.left _
  exact a.right _

theorem clean_pay (h : T.Covers d w J) (inj : Set.InjOn d.side ↑J)
    (n : ∀ i, 0 ≤ w i) (ne : J.Nonempty) (g : ∀ j ∈ J, d.clearAt j) :
    (T.clean.forest false).Pays (J.image d.side) (∏ i ∈ J, w i) := by
  refine forest_pay_inst J d.side w inj (fun i _ => n i) ?_ (Or.inr ne)
  intro i hi
  have a := h i hi
  rwa [part,if_pos (g _ hi)] at a

theorem mixed_pay (h : T.Covers d w J) (inj : Set.InjOn d.side ↑J)
    (n : ∀ i, 0 ≤ w i) (g : ¬∀ j ∈ J, d.clearAt j) :
    T.mixed.Pays (J.image d.side) (∏ i ∈ J, w i) := by
  let L := J.filter d.clearAt
  let M := J.filter fun j => ¬d.clearAt j
  have cle : (T.clean.forest true).Pays (L.image d.side) (∏ i ∈ L, w i) := by
    refine forest_pay_inst L d.side w (inj.mono (filter_subset _ _)) (fun i _ => n i) ?_ (Or.inl rfl)
    intro i hi
    obtain ⟨l,r⟩ := mem_filter.mp hi
    have a := h _ l
    rwa [part,if_pos r] at a
  have act : (T.dirty.forest false).Pays (M.image d.side) (∏ i ∈ M, w i) := by
    push Not at g
    obtain ⟨k,hk,l⟩ := g
    refine forest_pay_inst M d.side w (inj.mono (filter_subset _ _)) (fun i _ => n i) ?_
      (Or.inr ⟨k,mem_filter.mpr ⟨hk,l⟩⟩)
    intro i hi
    obtain ⟨s,r⟩ := mem_filter.mp hi
    have a := h _ s
    rwa [part,if_neg r] at a
  have r := cle.pair act merge (prod_nonneg fun i _ => n i)
  have eq : L ∪ M = J := by
    ext i
    simp only [L,M,mem_union,mem_filter]
    tauto
  rw [merge_image,eq] at r
  have mult : (∏ i ∈ L, w i) * (∏ i ∈ M, w i) = ∏ i ∈ J, w i := by
    have dis : Disjoint L M := disjoint_left.mpr fun _ a b => (mem_filter.mp b).2 (mem_filter.mp a).2
    rw [← prod_union dis,eq]
  rwa [mult] at r

end
end Round2.Catalog
