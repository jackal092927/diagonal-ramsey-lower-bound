module

public import Round2.Tree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Round2.Tree
open Finset
variable {E : Type} [DecidableEq E] {t : Tree E} {r i j : ℕ}
  {P : Test E} {w : Data E} {U W Y : Finset E}

/-- Includes the branch root. -/
inductive Below (t : Tree E) (r : ℕ) : ℕ → Prop
  | top : Below t r r
  | step {j : ℕ} : j ∈ t.nodes → j ≠ 0 → Below t r (t.parent j) → Below t r j

theorem Below.le (o : t.Occurs P w U W) (h : t.Below r i) : r ≤ i := by
  induction h with
  | top => exact le_rfl
  | step hj hj0 _ ih => exact Nat.le_trans ih (o.parent _ hj hj0).2.1.le

open scoped Classical in
noncomputable def prune (t : Tree E) (r : ℕ) (Y : Finset E) : Tree E :=
  { t with nodes := t.nodes.filter (fun i => i = r ∨ ¬ t.Below r i)
           block := fun i => if i = r then Y else t.block i }

omit [DecidableEq E] in
@[simp] theorem kept : i ∈ (t.prune r Y).nodes ↔
    i ∈ t.nodes ∧ (i = r ∨ ¬ t.Below r i) := by
  classical
  exact mem_filter

omit [DecidableEq E] in
theorem kept_sub : (t.prune r Y).nodes ⊆ t.nodes :=
  fun _ h => (kept.mp h).1

omit [DecidableEq E] in
theorem kept_off (hi : i ∈ (t.prune r Y).nodes) (hir : i ≠ r) : ¬ t.Below r i :=
  (kept.mp hi).2.resolve_left hir

omit [DecidableEq E] in
@[simp] theorem new_block : (t.prune r Y).block r = Y := if_pos rfl

omit [DecidableEq E] in
theorem old_block (hir : i ≠ r) :
    (t.prune r Y).block i = t.block i := if_neg hir

theorem parent_off (o : t.Occurs P w U W) (hi : i ∈ (t.prune r Y).nodes)
    (hi0 : i ≠ 0) : ¬ t.Below r (t.parent i) := by
  intro h
  have hm := kept_sub hi
  rcases (kept.mp hi).2 with e | hn
  · have a := Below.le o h
    have b := (o.parent i hm hi0).2.1
    omega
  · exact hn (.step hm hi0 h)

omit [DecidableEq E] in
theorem old_children (hi : i ∈ (t.prune r Y).nodes) (hir : i ≠ r) :
    (t.prune r Y).children i = t.children i := by
  ext j
  simp only [children, mem_filter, kept]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hj, h0, hp⟩
    refine ⟨⟨hj, ?_⟩, h0, hp⟩
    by_cases he : j = r
    · exact Or.inl he
    right
    intro h
    apply kept_off hi hir
    rw [← hp]
    cases h with
    | top => contradiction
    | step _ _ h => exact h

theorem new_children (o : t.Occurs P w U W) :
    (t.prune r Y).children r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨h, h0, hp⟩ := mem_filter.mp hj
  apply parent_off o h h0
  change t.parent j = r at hp
  rw [hp]
  exact .top

theorem old_group (hi : i ∈ (t.prune r Y).nodes) (hir : i ≠ r) :
    (t.prune r Y).group i = t.group i := by
  unfold group
  rw [old_children hi hir, old_block hir]
  rfl

theorem new_group (o : t.Occurs P w U W) :
    (t.prune r Y).group r = Y := by
  unfold group
  rw [new_children o, new_block, image_empty, sdiff_empty]

/-- A side branch and a legal alternative. The hit is allowed to be the entering link.
No test of compatibility with any *other* alternative is made. -/
structure Candidate (t : Tree E) (P : Test E) (w : Data E)
    (U W : Finset E) (mark r : ℕ) (Y : Finset E) : Prop where
  node : r ∈ t.nodes
  nonroot : r ≠ 0
  off : ¬ t.Below r mark
  clean : ∀ i ∈ t.nodes, t.Below r i → w.tag (t.link i) ≠ P.tag
  valid : P.blocks Y
  inside : Y ⊆ U
  large : 2 ≤ Y.card
  overlap : Y ∩ (t.support ∪ W) = {t.link r}
  earlier : t.children r = ∅ → P.rank Y < P.rank (t.block r)

def Fires (w : Data E) (v : E) (Y : Finset E) : Prop :=
  ∀ x ∈ Y, x ≠ v → w.color x = w.color v ∧ w.weight v < w.weight x

variable {mark : ℕ}

theorem Candidate.pivot (a : t.Candidate P w U W mark r Y) : t.link r ∈ Y :=
  (mem_inter.mp (a.overlap.symm ▸ mem_singleton_self (t.link r) :
    t.link r ∈ Y ∩ (t.support ∪ W))).1

theorem Candidate.only (a : t.Candidate P w U W mark r Y) {x : E}
    (hx : x ∈ Y) (h : x ∈ t.support ∪ W) : x = t.link r := by
  have hs := mem_inter.mpr ⟨hx, h⟩
  rw [a.overlap, mem_singleton] at hs
  exact hs

theorem Candidate.fresh (a : t.Candidate P w U W mark r Y) :
    Y.erase (t.link r) ⊆ U \ (t.support ∪ W) := by
  intro x hx
  obtain ⟨hn, hm⟩ := mem_erase.mp hx
  exact mem_sdiff.mpr ⟨a.inside hm, fun h => hn (a.only hm h)⟩

theorem Candidate.different (a : t.Candidate P w U W mark r Y)
    (hi : i ∈ t.nodes) : Y ≠ t.block i := by
  intro e
  have sub : Y ⊆ ({t.link r} : Finset E) := by
    intro x hx
    exact mem_singleton.mpr (a.only hx (mem_union_left _ (mem_biUnion.mpr
      ⟨i, hi, e ▸ hx⟩)))
  have h := card_le_card sub
  rw [card_singleton] at h
  exact Nat.not_succ_le_self 1 (a.large.trans h)

theorem Candidate.shorter (o : t.Occurs P w U W) (a : t.Candidate P w U W mark r Y) :
    (t.prune r Y).Earlier t P := by
  by_cases he : (t.prune r Y).nodes = t.nodes
  · right
    refine ⟨congrArg Finset.card he, ?_⟩
    have hl : t.children r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h, h0, hp⟩ := mem_filter.mp hj
      have hk : j ∈ (t.prune r Y).nodes := he.symm ▸ h
      have hne : j ≠ r := by
        intro e
        subst j
        exact (o.parent r h h0).2.1.ne hp
      exact kept_off hk hne (.step h h0 (hp.symm ▸ Below.top))
    unfold cost
    rw [he]
    apply sum_lt_sum
    · intro i _
      by_cases e : i = r
      · subst i
        rw [new_block]
        exact (a.earlier hl).le
      · rw [old_block e]
    · exact ⟨r, a.node, by rw [new_block]; exact a.earlier hl⟩
  · exact Or.inl (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨kept_sub, he⟩))
end Round2.Tree
