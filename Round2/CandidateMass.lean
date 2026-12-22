module

public import Round2.Alternatives

@[expose] public section
open Finset MeasureTheory
namespace Round2.Aux
noncomputable section
open scoped Classical

variable {E V : Type} [DecidableEq E] {K : Geometry E V} {v : E}
  {r m : ℕ} {U W I : Finset E} {t : Tree E} {P : Test E} {B : Finset (Aux E)}
  {y : Data E} {d₂ : ℕ}

/-- Number of blocks containing two prescribed distinct variables. -/
def Codegree (K : Geometry E V) (d₂ : ℕ) :=
  ∀ v w : E, w ≠ v → (K.blocks.filter (fun Y => v ∈ Y ∧ w ∈ Y)).card ≤ d₂

theorem lost_candidates (h : Codegree K d₂) {D : Finset (Finset E)}
    (sub : D ⊆ K.blocks) (all : ∀ Y ∈ D, v ∈ Y) (hv : v ∈ I) :
    D.card ≤ (D.filter (fun Y => Y ∩ I = {v})).card + I.card*d₂ := by
  let bad := fun u => K.blocks.filter fun Y => v ∈ Y ∧ u ∈ Y
  have cover : D.filter (fun Y => ¬ Y ∩ I = {v}) ⊆ (I.erase v).biUnion bad := by
    intro Y hY
    obtain ⟨hd, hn⟩ := mem_filter.mp hY
    by_contra no
    apply hn
    apply Subset.antisymm
    · intro u hu
      obtain ⟨hy, hi⟩ := mem_inter.mp hu
      by_contra ne
      exact no (mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨fun e => ne (mem_singleton.mpr e), hi⟩,
        mem_filter.mpr ⟨sub hd, all _ hd, hy⟩⟩)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨all _ hd, hv⟩)
  have hc := card_biUnion_le_card_mul (I.erase v) bad d₂
    (fun u hu => h v u (mem_erase.mp hu).1)
  have hl := (card_le_card cover).trans (hc.trans
    (Nat.mul_le_mul_right d₂ (card_le_card (erase_subset v I))))
  exact (card_filter_add_card_filter_not (s := D) (fun Y => Y ∩ I = {v})).symm.le.trans
    (Nat.add_le_add_left hl _)

def available (K : Geometry E V) (P : Test E) (t : Tree E) (U : Finset E) (r : ℕ) :=
  K.blocks.filter fun Y => Y ⊆ U ∧ t.link r ∈ Y ∧
    (t.children r = ∅ → P.rank Y < P.rank (t.block r))

/-- The nominal count uses the actual U. It uses the rank cutoff only at
leaves. The overlap loss is paid even for an empty list of survivors. -/
theorem pool_mass [MeasurableSpace (Data E)] (μ : Measure (Data E)) (h : Codegree K d₂)
    (Pblocks : ∀ ⦃Y⦄, Y ∈ K.blocks → P.blocks Y) (large : ∀ Y ∈ K.blocks, 2 ≤ Y.card) (o : t.Occurs P y U W)
    (hr : r ∈ t.nodes) (hr0 : r ≠ 0) (off : ¬ t.Below r m)
    (clean : ∀ i ∈ t.nodes, t.Below r i → y.tag (t.link i) ≠ P.tag)
    (hc : cool K B (t.link r)) {u L : ℝ} (hu : 0 ≤ u) (hL : u ≤ L)
    (price : ∀ Y ∈ available K P t U r, Y ∩ (t.support ∪ W) = {t.link r} →
      u ≤ μ.real (offer y (t.link r) Y).event) :
    (available K P t U r).card * u - ((t.support ∪ W).card : ℝ) * d₂ * L ≤
      fiberMass pivot (q (system K) μ) (pool K B t m P U W y) (t.link r) := by
  let D := available K P t U r
  let I := t.support ∪ W
  let Z := D.filter (fun Y => Y ∩ I = {t.link r})
  let mk := offer y (t.link r)
  have hv : t.link r ∈ I := mem_union_left _ (mem_biUnion.mpr
    ⟨r, hr, (mem_sdiff.mp (o.entry r hr hr0).1).1⟩)
  have lost : D.card ≤ Z.card + I.card*d₂ := lost_candidates h (filter_subset _ _)
    (fun _ hm => (mem_filter.mp hm).2.2.1) hv
  have sub : Z.image mk ⊆ (pool K B t m P U W y).filter (fun a => a.pivot = t.link r) := by
    intro a ha
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp ha
    obtain ⟨hd, he⟩ := mem_filter.mp hY
    obtain ⟨hb, hs, _, hl⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨r,Y,hb,hc,
      ⟨hr,hr0,off,clean,Pblocks hb,hs,large _ hb,he,hl⟩, rfl⟩, rfl⟩
  have inj : Function.Injective mk := fun _ _ he => congrArg Aux.block he
  have loss : (D.card:ℝ)*u - (I.card:ℝ)*d₂*L ≤ (Z.card:ℝ)*u := by
    have le : (D.card:ℝ) ≤ Z.card + (I.card:ℝ)*d₂ := by exact_mod_cast lost
    linarith only [mul_le_mul_of_nonneg_right le hu,
      mul_le_mul_of_nonneg_left hL (show 0 ≤ (I.card:ℝ)*d₂ by positivity)]
  refine loss.trans ?_
  calc
    _ = ∑ _ ∈ Z.image mk, u := by rw [sum_const, nsmul_eq_mul, card_image_of_injective _ inj]
    _ ≤ ∑ a ∈ Z.image mk, q (system K) μ a := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp ha
      exact price _ (mem_filter.mp hY).1 (mem_filter.mp hY).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => measureReal_nonneg)

end
end Round2.Aux
