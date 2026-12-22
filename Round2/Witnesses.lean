module

public import Round2.Hits

@[expose] public section

namespace Round2
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

namespace Rule
variable {E : Type} [DecidableEq E] {S U W : Finset E} {w : Data E}
  {g : Rule E} {base : Finset (Finset E)} {m : ℕ}

def pairs (base : Finset (Finset E)) (W : Finset E) :=
  (base ×ˢ base).filter fun a => a.1 ≠ a.2 ∧ 2 ≤ (a.1 ∩ a.2).card ∧
    ¬Disjoint a.1 W ∧ (a.2 ∩ W).card ≤ (a.1 ∩ W).card

def duo (a : Finset E × Finset E) : Finset (Finset E) := {a.1,a.2}

@[simp] theorem span_duo (a : Finset E × Finset E) : spanSet (duo a) = a.1 ∪ a.2 := by
  simp [duo,spanSet]

def clusters (base : Finset (Finset E)) (W : Finset E) (m t : ℕ) :=
  base.powerset.filter fun A => A.Nonempty ∧ Joined A ∧ LinearBlocks A ∧
    A.card ≤ t ∧ ¬Disjoint (spanSet A) W ∧
    ((spanSet A).card ≤ A.card*(m-1) ∨ 2 ≤ (spanSet A ∩ W).card)

def allDanger (g : Rule E) (A : Finset (Finset E)) :=
  {w | ∀ F ∈ A, ∃ b, g.danger w F b}

def weight (p : ℝ) (W : Finset E) (A : Finset (Finset E)) :=
  (2:ℝ)^A.card * ((1+p)/2)^(spanSet A \ W).card

theorem pair_cover (t : ¬Disjoint S W) (a : g.PairCase S w)
    (h : ∀ F ∈ g.blocks, F ⊆ S → F ∈ base) :
    ∃ i ∈ pairs base W, spanSet (duo i) = S ∧ w ∈ g.allDanger (duo i) := by
  have orient {F G} (f : g.dangerous S w F) (z : g.dangerous S w G)
      (ne : F ≠ G) (m : 2 ≤ (F ∩ G).card) (eq : F ∪ G = S)
      (le : (G ∩ W).card ≤ (F ∩ W).card) :
      ∃ i ∈ pairs base W, spanSet (duo i) = S ∧ w ∈ g.allDanger (duo i) := by
    have hit : ¬Disjoint F W := by
      obtain ⟨e,he,hw⟩ := not_disjoint_iff.mp t
      rw [← eq] at he
      rcases mem_union.mp he with b | b
      · exact not_disjoint_iff.mpr ⟨e,b,hw⟩
      have pc := card_pos.mpr (show (G ∩ W).Nonempty from ⟨e,mem_inter.mpr ⟨b,hw⟩⟩)
      exact fun no => (pc.trans_le le).ne' (by rw [disjoint_iff_inter_eq_empty.mp no,card_empty])
    refine ⟨(F,G),mem_filter.mpr ⟨mem_product.mpr ⟨h _ f.1 f.2.1,h _ z.1 z.2.1⟩,
      ne,m,hit,le⟩,by rw [span_duo]; exact eq,?_⟩
    intro Y hy
    simp only [duo,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact f.2.2
    exact z.2.2
  obtain ⟨F,G,f,z,ne,m,eq⟩ := a
  rcases le_total (G ∩ W).card (F ∩ W).card with le | le
  · exact orient f z ne m eq le
  · rw [inter_comm] at m
    rw [union_comm] at eq
    exact orient z f ne.symm m eq le

theorem cluster_cover (t : ¬Disjoint S W) (a : g.Cluster m S W w)
    (h : ∀ F ∈ g.blocks, F ⊆ S → F ∈ base) :
    ∃ A ∈ clusters base W m (g.H+2*g.M+2), spanSet A = S ∧ w ∈ g.allDanger A := by
  obtain ⟨A,ne,j,l,d,le,rfl,k⟩ := a
  have sub : A ⊆ base := fun F hf => h F (d F hf).1 (d F hf).2.1
  exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr sub,ne,j,l,le,t,k⟩,rfl,fun F hf => (d F hf).2.2⟩

end Rule
end
end Round2
