module

public import Round2.Enumeration

@[expose] public section

namespace Round2.Aux
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
variable {E V : Type} [DecidableEq E] [Fintype E]
  {U W : Finset E} {g : Rule E} {J : Finset (Test E)}
  {K : Geometry E V} {B : Finset (Aux E)} {s : Scale}
  {pin : Set (Data E)} {n d₂ : ℕ} {ω : ℝ}

/-- These are local quantities only. Neither term conditions on which tree
wins, or includes the fresh avoidance event. -/
def localSum (D : Table K B J U W) (g : Rule E) (s : Scale) (n : ℕ)
    (pin : Set (Data E)) : ℝ :=
  let ν := cond (draw E n) pin
  (∑ A : ↥(supports g s U W), ν.real (g.exceptional J A.val W)) +
  ∑ d : ↥D.trees, ∫ w, (d.val.localSet U W).indicator
      (fun z => rebate s d.val.Q (d.val.amount s z)) w ∂ν

theorem sum_items (D : Table K B J U W) (g : Rule E) (s : Scale) (n d₂ : ℕ)
    (pin : Set (Data E)) :
    (∑ i, (item D g s n d₂ pin i).localIntegral s) = localSum D g s n pin := by
  rw [Fintype.sum_sum_type]
  unfold localSum
  dsimp only
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => exceptional_price (g.exceptional_meas _ _ _)
  · rfl

/-- A finite family before bounding the total local weight. -/
structure ListOfTerms (F : Events E (Aux E) (Data E)) (μ : Measure (Data E))
    (G : Finset E → Set (Data E)) (s : Scale) (U W : Finset E) (B : Finset (Aux E))
    (q0 : ℝ) (bad : Set (Data E)) where
  size : ℕ
  terms : Fin size → Term E (Aux E) (Data E)
  M : ℝ
  T : ℝ
  covers : bad ⊆ ⋃ i, (terms i).piece
  sound : ∀ i, Sound (terms i) F μ G s U W B q0 M T

variable [NeZero n]

def enumeration (D : Table K B J U W) (c : Counts K s ω) (code : Codegree K d₂)
    (hs : Slack s) (old : Valid K U B) (ready : Ready K g B J)
    (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin)) :
    ListOfTerms (system K) (draw E n) g.intrinsic s U W B ((draw E n).real pin)
      (pin ∩ Failure (system K) g.intrinsic U W B) where
  size := Fintype.card (Index D g s)
  terms := item D g s n d₂ pin ∘ (Fintype.equivFin _).symm
  M := sizeCost g s
  T := massCost g s W d₂
  covers := by
    intro w hw
    have u : ∀ X ∈ g.blocks, X.card = s.m := by rw [ready.blocks]; exact c.uniform
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (table_covers D u pin n d₂ hw)
    refine Set.mem_iUnion.mpr ⟨Fintype.equivFin _ i,?_⟩
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi
  sound := fun _ => table_sound D c code hs old ready hp hl _

theorem enumeration_exists (c : Counts K s ω) (code : Codegree K d₂)
    (hs : Slack s) (old : Valid K U B) (ready : Ready K g B J)
    (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin)) :
    Nonempty (ListOfTerms (system K) (draw E n) g.intrinsic s U W B ((draw E n).real pin)
      (pin ∩ Failure (system K) g.intrinsic U W B)) := by
  obtain ⟨D⟩ := table_exists K B J U W
  exact ⟨enumeration D c code hs old ready hp hl⟩

def Budget (K : Geometry E V) (g : Rule E) (s : Scale) (J : Finset (Test E))
    (n d₂ : ℕ) (U W : Finset E) (B : Finset (Aux E)) (pin : Set (Data E)) :=
  ∃ D : Table K B J U W, overhead s (sizeCost g s) (massCost g s W d₂) *
    localSum D g s n pin ≤ s.eps

theorem cover_of_budget (c : Counts K s ω) (code : Codegree K d₂)
    (hs : Slack s) (old : Valid K U B) (ready : Ready K g B J)
    (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (total : Budget K g s J n d₂ U W B pin) :
    Nonempty (Cover (system K) (draw E n) g.intrinsic s U W B ((draw E n).real pin)
      (pin ∩ Failure (system K) g.intrinsic U W B)) := by
  obtain ⟨D,hd⟩ := total
  let a := enumeration (n := n) D c code hs old ready hp hl
  refine ⟨⟨a.size,a.terms,a.M,a.T,a.covers,a.sound,?_⟩⟩
  have eq : ∑ i, (a.terms i).localIntegral s = localSum D g s n pin := by
    rw [← sum_items D g s n d₂ pin]
    exact Equiv.sum_comp (Fintype.equivFin (Index D g s)).symm
      (fun i => (item D g s n d₂ pin i).localIntegral s)
  rw [eq]
  exact hd

end
end Round2.Aux
