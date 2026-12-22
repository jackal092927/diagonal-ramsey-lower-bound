module

public import Round2.WitnessSum

@[expose] public section

namespace Round2
open Finset
open scoped Classical
noncomputable section

/-- The encoding may have several preimages, but every source term has at
least one paying preimage and each target term pays for at most one source. -/
theorem sum_cover {α β γ : Type} (A : Finset α) (B : Finset β) (C : β → Finset γ)
    (f : α → ℝ) (g : β → γ → ℝ) (j : β → γ → α)
    (hn : ∀ b ∈ B, ∀ c ∈ C b, 0 ≤ g b c)
    (h : ∀ a ∈ A, ∃ b ∈ B, ∃ c ∈ C b, j b c = a ∧ f a ≤ g b c) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, ∑ c ∈ C b, g b c := by
  let u := fun a b c => if j b c = a then g b c else 0
  have n (a) (b) (hb : b ∈ B) (c) (hc : c ∈ C b) : 0 ≤ u a b c :=
    ite_nonneg (hn b hb c hc) le_rfl
  refine le_trans (b := ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C b, u a b c) ?_ ?_
  · apply sum_le_sum
    intro a ha
    obtain ⟨b,hb,c,hc,e,le⟩ := h a ha
    refine le.trans (le_trans ?_ (single_le_sum (fun z hz => sum_nonneg (n a z hz)) hb))
    exact le_trans (by simp [u,e] : g b c ≤ u a b c) (single_le_sum (n a b hb) hc)
  · rw [sum_comm]
    apply sum_le_sum
    intro b hb
    rw [sum_comm]
    apply sum_le_sum
    intro c hc
    unfold u
    rw [sum_ite_eq]
    split
    · exact le_rfl
    exact hn b hb c hc

namespace Rule
variable {E : Type} [DecidableEq E] {A B L : Finset (Finset E)} {W Y : Finset E}
  {n m t : ℕ}

def roots (L : Finset (Finset E)) (W : Finset E) (n : ℕ) :=
  L.powerset.filter fun A => Joined A ∧ LinearBlocks A ∧ A.card ≤ n ∧
    (A = ∅ ∨ ¬Disjoint (spanSet A) W)

def extend (L : Finset (Finset E)) (W : Finset E) (B : Finset (Finset E)) :=
  L.filter fun Y => Y ∉ B ∧ ¬Disjoint Y (W ∪ spanSet B) ∧
    ∀ X ∈ B, (Y ∩ X).card ≤ 1

theorem empty_roots (L : Finset (Finset E)) (W : Finset E) (n : ℕ) :
    ∅ ∈ roots L W n := by
  rw [roots, mem_filter]
  simp [Joined,LinearBlocks]

theorem peel_root (h : A ∈ roots L W (n+1)) (ne : A ≠ ∅) :
    ∃ B ∈ roots L W n, ∃ Y ∈ extend L W B, insert Y B = A := by
  obtain ⟨s,j,lin,bound,r⟩ := mem_filter.mp h
  have sub := mem_powerset.mp s
  obtain ⟨e,he,hw⟩ := not_disjoint_iff.mp (r.resolve_left ne)
  obtain ⟨X,hx,ht⟩ := mem_biUnion.mp he
  by_cases one : A.card = 1
  · have eq : A = {X} := by
      obtain ⟨Z,rfl⟩ := card_eq_one.mp one
      rw [mem_singleton.mp hx]
    refine ⟨∅,empty_roots _ _ _,X,mem_filter.mpr ⟨sub hx,notMem_empty _,
      not_disjoint_iff.mpr ⟨e,ht,mem_union_left _ hw⟩,by simp⟩,eq.symm⟩
  have cp := card_pos.mpr (show A.Nonempty from ⟨X,hx⟩)
  obtain ⟨B,xb,jb,Y,yb,g,rfl⟩ := j.peel hx (by omega)
  rw [card_insert_of_notMem yb] at bound
  have k : B ⊆ insert Y B := subset_insert _ _
  have l : LinearBlocks B := fun F f G z => lin F (k f) G (k z)
  have hit : ¬Disjoint (spanSet B) W :=
    not_disjoint_iff.mpr ⟨e,sub_span xb ht,hw⟩
  obtain ⟨v,hv,z⟩ := not_disjoint_iff.mp g
  refine ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans k sub),jb,l,by omega,Or.inr hit⟩,
    Y,mem_filter.mpr ⟨sub (mem_insert_self _ _),yb,not_disjoint_iff.mpr
      ⟨v,hv,mem_union_right _ z⟩,fun F hf => ?_⟩,rfl⟩
  exact lin Y (mem_insert_self _ _) F (k hf) fun eq => yb (eq.symm ▸ hf)

theorem deficit (a : A ∈ clusters L W m t) (unif : ∀ Y ∈ L, Y.card = m) :
    A ∈ roots L W t ∧ (spanSet A \ W).card < A.card * (m-1) := by
  obtain ⟨s,ne,j,lin,le,h,d⟩ := mem_filter.mp a
  have sub := mem_powerset.mp s
  refine ⟨mem_filter.mpr ⟨s,j,lin,le,Or.inr h⟩,?_⟩
  have b := span_bound j (fun Y hy => unif Y (sub hy)) ne
  obtain ⟨e,he,hw⟩ := not_disjoint_iff.mp h
  have pc := card_pos.mpr (show (spanSet A ∩ W).Nonempty from ⟨e,mem_inter.mpr ⟨he,hw⟩⟩)
  have := card_sdiff_add_card_inter (spanSet A) W
  omega

end Rule
end
end Round2
