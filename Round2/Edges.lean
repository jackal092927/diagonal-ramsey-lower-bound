module

public import Round2.Graph
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Round2
open Finset
noncomputable section

abbrev Edge (V : Type) := {e : Finset V // e.card = 2}

namespace Edge
variable {V : Type} [DecidableEq V] [Fintype V]

instance instEdge : Fintype (Edge V) :=
  Fintype.ofFinset (powersetCard 2 univ) (fun s => by simp; rfl)

def clique (X : Finset V) : Finset (Edge V) := univ.filter fun e => e.val ⊆ X

@[simp] theorem mem_clique {X : Finset V} {e : Edge V} :
    e ∈ clique X ↔ e.val ⊆ X := by simp [clique]

theorem card_clique (X : Finset V) : (clique X).card = X.card.choose 2 := by
  have eq : (clique X).image Subtype.val = X.powersetCard 2 := by
    ext e
    rw [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mem_clique.mp ha, a.property⟩
    · rintro ⟨ha, he⟩
      exact ⟨⟨e, he⟩, mem_clique.mpr ha, rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective, eq, card_powersetCard]

theorem card_edges : Fintype.card (Edge V) = (Fintype.card V).choose 2 := by
  have eq : clique (univ : Finset V) = univ := by ext; simp
  simpa only [eq, card_univ] using card_clique (univ : Finset V)

theorem inter_clique (X Y : Finset V) : clique X ∩ clique Y = clique (X ∩ Y) := by
  ext e
  rw [mem_inter, mem_clique, mem_clique, mem_clique, subset_inter_iff]

theorem block_overlap (X Y : Finset V) :
    (clique X ∩ clique Y).card = (X ∩ Y).card.choose 2 := by
  rw [inter_clique, card_clique]

def blocks (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) :=
  (powersetCard k (univ : Finset V)).image clique

theorem uniform {k : ℕ} {Y : Finset (Edge V)} (h : Y ∈ blocks V k) :
    Y.card = k.choose 2 := by
  obtain ⟨X, hx, rfl⟩ := mem_image.mp h
  rw [card_clique, (mem_powersetCard.mp hx).2]

def supersets (A : Finset V) (k : ℕ) :=
  (powersetCard k (univ : Finset V)).filter (fun X => A ⊆ X)

theorem supersets_card (A : Finset V) (k : ℕ) (h : A.card ≤ k) :
    (supersets A k).card = (Fintype.card V - A.card).choose (k-A.card) := by
  let D := supersets A k
  have inj : Set.InjOn (fun X => X \ A) ↑D := by
    intro X hx Y hy he
    simpa only [sdiff_union_of_subset (mem_filter.mp hx).2,
      sdiff_union_of_subset (mem_filter.mp hy).2] using congrArg (fun Z => Z ∪ A) he
  have eq : D.image (fun X => X \ A) = (univ \ A).powersetCard (k - A.card) := by
    ext X
    rw [mem_image, mem_powersetCard]
    constructor
    · rintro ⟨Y, hy, rfl⟩
      obtain ⟨hY, hm⟩ := mem_filter.mp hy
      exact ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
        by rw [card_sdiff_of_subset hm, (mem_powersetCard.mp hY).2]⟩
    · rintro ⟨sub, hX⟩
      have hd := (subset_sdiff.mp sub).2
      refine ⟨X ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_right⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hX, Nat.sub_add_cancel h]
      · ext x
        rw [mem_sdiff, mem_union]
        exact ⟨fun e => e.1.resolve_right e.2, fun hx => ⟨Or.inl hx, disjoint_left.mp hd hx⟩⟩
  rw [← card_image_iff.mpr inj, eq, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

theorem through (e : Edge V) {k : ℕ} (hk : 2 ≤ k) :
    ((blocks V k).filter fun Y => e ∈ Y).card ≤ (Fintype.card V - 2).choose (k-2) := by
  have h : (blocks V k).filter (fun Y => e ∈ Y) ⊆ (supersets e.val k).image clique := by
    intro Y hy
    obtain ⟨hY, hm⟩ := mem_filter.mp hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, mem_clique.mp hm⟩, rfl⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [supersets_card _ _ (e.property.symm ▸ hk), e.property]

theorem through_two (e f : Edge V) {k : ℕ} (h : f ≠ e) (hk : 3 ≤ k) :
    ((blocks V k).filter fun Y => e ∈ Y ∧ f ∈ Y).card ≤
      (Fintype.card V - 3).choose (k-3) := by
  have hn : ¬ f.val ⊆ e.val :=
    fun hs => h (Subtype.ext (eq_of_subset_of_card_le hs (e.property.trans f.property.symm).le))
  obtain ⟨v,hf,he⟩ := not_subset.mp hn
  let A := insert v e.val
  have ha : A.card = 3 := by rw [show A = _ from rfl, card_insert_of_notMem he, e.property]
  have hs : (blocks V k).filter (fun Y => e ∈ Y ∧ f ∈ Y) ⊆ (supersets A k).image clique := by
    intro Y hy
    obtain ⟨hY, h1, h2⟩ := mem_filter.mp hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, insert_subset (mem_clique.mp h2 hf)
      (mem_clique.mp h1)⟩, rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [supersets_card _ _ (ha.le.trans hk), ha]

def pair (a b : V) (h : a ≠ b) : Edge V :=
  ⟨{a,b}, by rw [card_insert_of_notMem (by simpa using h), card_singleton]⟩

def graph (c : Edge V → Bool) : SimpleGraph V where
  Adj a b := ∃ h : a ≠ b, c (pair a b h) = true
  symm := ⟨by
    intro a b h
    obtain ⟨h,e⟩ := h
    exact ⟨h.symm, by rwa [show pair b a h.symm = pair a b h by
      apply Subtype.ext; exact Finset.pair_comm b a]⟩⟩
  loopless := ⟨fun _ h => h.choose rfl⟩

def Proper (c : Edge V → Bool) (k : ℕ) : Prop :=
  ∀ Y ∈ blocks V k, ¬ ∃ b, ∀ e ∈ Y, c e = b

theorem of_coloring {n k : ℕ} {c : Edge (Fin n) → Bool} (hc : Proper c k) :
    n < R k := by
  apply avoids_iff.mp
  refine ⟨graph c, ?_, ?_⟩
  · intro X hx
    apply hc (clique X) (mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hx.card_eq⟩))
    refine ⟨true, ?_⟩
    intro e he
    obtain ⟨a,b,ne,hp⟩ := card_eq_two.mp e.property
    have s := mem_clique.mp he
    rw [hp] at s
    have ha := s (mem_insert_self _ _)
    have hb := s (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨h,hc⟩ := hx.isClique ha hb ne
    rwa [show e = pair a b h from Subtype.ext hp]
  · intro X hx
    apply hc (clique X) (mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hx.card_eq⟩))
    refine ⟨false, ?_⟩
    intro e he
    obtain ⟨a,b,ne,hp⟩ := card_eq_two.mp e.property
    have s := mem_clique.mp he
    rw [hp] at s
    have ha := s (mem_insert_self _ _)
    have hb := s (mem_insert_of_mem (mem_singleton_self _))
    apply Bool.eq_false_iff.mpr
    intro hh
    exact hx.isIndepSet ha hb ne ⟨ne, by rwa [show pair a b ne = e from Subtype.ext hp.symm]⟩

end Edge
end
end Round2
