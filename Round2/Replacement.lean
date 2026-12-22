module

public import Round2.Cut

@[expose] public section
namespace Round2.Tree

open Finset
variable {E : Type} [DecidableEq E] {t : Tree E} {r i j mark : ℕ}
  {P : Test E} {w : Data E} {U W Y : Finset E}

def Marked (t : Tree E) (mark : ℕ) (W : Finset E) : Prop :=
  mark ∈ t.nodes ∧ ∃ v ∈ t.block mark, v ∈ W

theorem Occurs.exists_mark (o : t.Occurs P w U W) : ∃ m, t.Marked m W := by
  obtain ⟨v, hv⟩ := o.one
  have h : v ∈ t.support ∩ W := hv.symm ▸ mem_singleton_self v
  obtain ⟨hs, hw⟩ := mem_inter.mp h
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hs
  exact ⟨i, hi, v, hv, hw⟩

theorem Candidate.active (a : t.Candidate P w U W mark r Y) :
    t.tagged w P.tag ⊆ (t.prune r Y).tagged w P.tag := by
  intro i hi
  obtain ⟨hm, h0, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨kept.mpr ⟨hm, Or.inr (fun h => a.clean i hm h he)⟩, h0, he⟩

theorem Candidate.keep_hit (a : t.Candidate P w U W mark r Y) (m : t.Marked mark W)
    (o : t.Occurs P w U W) : (t.prune r Y).support ∩ W = t.support ∩ W := by
  obtain ⟨v, hv⟩ := o.one
  obtain ⟨hm, x, hx, hw⟩ := m
  have eq : x = v := mem_singleton.mp (hv ▸ mem_inter.mpr
    ⟨show x ∈ t.support from mem_biUnion.mpr ⟨mark, hm, hx⟩, hw⟩)
  apply Subset.antisymm
  · intro y hy
    obtain ⟨hs, hyw⟩ := mem_inter.mp hy
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hs
    refine mem_inter.mpr ⟨?_, hyw⟩
    by_cases e : i = r
    · subst i
      rw [new_block] at hyi
      rw [a.only hyi (mem_union_right _ hyw)]
      exact mem_biUnion.mpr ⟨r, a.node,
        (mem_sdiff.mp (o.entry _ a.node a.nonroot).1).1⟩
    · rw [old_block e] at hyi
      exact mem_biUnion.mpr ⟨i, kept_sub hi, hyi⟩
  · rw [hv, ← eq, singleton_subset_iff]
    refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨mark, kept.mpr ⟨hm, Or.inr a.off⟩, ?_⟩, hw⟩
    rw [old_block (show mark ≠ r from fun he => a.off (he.symm ▸ Below.top))]
    exact hx

/-- Any old node containing the incoming link other than the branch root must be
its parent. In particular the entering link can itself be the unique hit. -/
theorem Candidate.touch (a : t.Candidate P w U W mark r Y) (o : t.Occurs P w U W)
    (hi : i ∈ t.nodes) (hne : i ≠ r) {x : E} (hx : x ∈ Y) (hxi : x ∈ t.block i) :
    t.parent r = i ∧ t.link r = x := by
  have h := a.only hx (mem_union_left _ (mem_biUnion.mpr ⟨_, hi, hxi⟩))
  subst x
  have hv := (mem_sdiff.mp (o.entry _ a.node a.nonroot).1).1
  rcases o.meet _ a.node _ hi hne.symm _ hv hxi with h | h
  · exact h.2
  · exact (hne (o.links _ hi h.1 _ a.node a.nonroot h.2.2)).elim

theorem replace (o : t.Occurs P w U W) (m : t.Marked mark W)
    (a : t.Candidate P w U W mark r Y) (hf : Fires w (t.link r) Y) :
    (t.prune r Y).Occurs P w U W := by
  have h0 : 0 ∈ (t.prune r Y).nodes := by
    refine kept.mpr ⟨o.root, Or.inr (fun h => a.nonroot ?_)⟩
    exact Nat.eq_zero_of_le_zero (Below.le o h)
  obtain ⟨hin, hfree, _⟩ := o.entry _ a.node a.nonroot
  have hc := o.mono _ a.node _ hin
  refine ⟨h0, (card_le_card kept_sub).trans o.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    o.hits.trans (card_le_card a.active), by rw [a.keep_hit m o]; exact o.one⟩
  · intro i hi
    by_cases e : i = r
    · subst i
      rw [new_block]
      exact ⟨a.valid, a.inside⟩
    rw [old_block e]
    exact o.valid _ (kept_sub hi)
  · intro i hi
    by_cases e : i = r
    · subst i
      rw [new_children o, card_empty]
      exact lt_of_le_of_lt (Nat.zero_le _) (o.arity _ a.node)
    rw [old_children hi e]
    exact o.arity _ (kept_sub hi)
  · intro i hi hi0
    obtain ⟨hp, hlt, hl, hne⟩ := o.parent _ (kept_sub hi) hi0
    have ho := parent_off o hi hi0
    refine ⟨kept.mpr ⟨hp, Or.inr ho⟩, hlt, ?_, hne⟩
    change t.link i ∈ (t.prune r Y).block (t.parent i)
    rw [old_block (show t.parent i ≠ r from fun e => ho (e.symm ▸ Below.top))]
    exact hl
  · exact fun _ hi hi0 _ hj hj0 => o.links _ (kept_sub hi) hi0 _ (kept_sub hj) hj0
  · intro i hi j hj he
    by_cases ei : i = r
    · subst i
      by_cases ej : j = r
      · exact ej.symm
      rw [new_block, old_block ej] at he
      exact (a.different (kept_sub hj) he).elim
    rw [old_block ei] at he
    by_cases ej : j = r
    · subst j
      rw [new_block] at he
      exact (a.different (kept_sub hi) he.symm).elim
    rw [old_block ej] at he
    exact o.distinct _ (kept_sub hi) _ (kept_sub hj) he
  · intro i hi j hj hn x hxi hxj
    by_cases ei : i = r
    · subst i
      rw [new_block] at hxi
      rw [old_block hn.symm] at hxj
      exact Or.inl ⟨a.nonroot, a.touch o (kept_sub hj) hn.symm hxi hxj⟩
    rw [old_block ei] at hxi
    by_cases ej : j = r
    · subst j
      rw [new_block] at hxj
      exact Or.inr ⟨a.nonroot, a.touch o (kept_sub hi) hn hxj hxi⟩
    rw [old_block ej] at hxj
    exact o.meet _ (kept_sub hi) _ (kept_sub hj) hn _ hxi hxj
  · intro i hi x hx
    by_cases e : i = r
    · subst i
      rw [new_group o] at hx
      by_cases he : x = t.link r
      · exact he.symm ▸ hc
      exact (hf x hx he).1.trans hc
    rw [old_group hi e] at hx
    exact o.mono _ (kept_sub hi) _ hx
  · intro i hi hi0
    by_cases e : i = r
    · subst i
      rw [new_group o]
      exact ⟨a.pivot, hfree, fun x hx hn => (hf x hx hn).2⟩
    rw [old_group hi e]
    exact o.entry _ (kept_sub hi) hi0
  · rw [old_group h0 (Ne.symm a.nonroot)]
    exact o.stop

/-- All alternatives are avoided in the *same* sample. -/
theorem Selected.avoid (h : t.Selected P w U W) (m : t.Marked mark W) :
    ∀ r Y, t.Candidate P w U W mark r Y → ¬ Fires w (t.link r) Y := by
  intro r Y a hf
  exact h.2 _ (replace h.1 m a hf) (a.shorter h.1)

end Round2.Tree
