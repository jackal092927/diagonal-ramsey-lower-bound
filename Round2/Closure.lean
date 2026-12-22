module

public import Round2.Overlap

@[expose] public section

/-! The combinatorial inputs are exposed in the type of
positive_of_covers. No Independence, (3), (4), (5), (6) or (7) premises. -/
namespace Round2.Aux
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {E V : Type} [DecidableEq E] [Fintype E] {K : Geometry E V} {s : Scale}
  {n : ℕ} [NeZero n] {G : Finset E → Set (Data E)} {ω : ℝ}

/-- The induction for the actual product law, assuming counts, scalar slack,
a hereditary measurable local event G, and the two finite enumerations. -/
theorem positive_of_covers (c : Counts K s ω) (hs : Slack s)
    (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W)
    (loc : ∀ U, Local U (fun w => w ∈ G U))
    (gm : ∀ U, MeasurableSet (G U)) (base : G ∅ = Set.univ)
    (pay : s.r * (Fintype.card E : ℝ) ≤ (s.gamma - s.alpha) * (s.tau * s.cap))
    (single : ∀ U, ∀ x ∈ U, Nonempty
      (Cover (system K) (draw E n) G s U {x} ∅ 1 (G (U.erase x) \ G U)))
    (pinned : ∀ U a B, Valid K U (insert a B) → a ∉ B → (B.image pivot).card ≤ s.cap →
      Nonempty (Cover (system K) (draw E n) G s U a.supp B ((draw E n).real a.event)
        (a.event ∩ Failure (system K) G U a.supp B))) :
    0 < (draw E n).real (G univ) ∧ (G univ).Nonempty := by
  have law := laws c hs n
  have inputs := inputs_from_covers law hs (fun _ => Valid.empty) single pinned
  exact positive_good law hs (outside K n her loc gm) (outside_free K n) base pay inputs univ

/-- The nominal mass used in (10) for an eligible link. -/
theorem concrete_mass {t : Tree E} {P : Test E} {y : Data E} {U W : Finset E}
    {B : Finset (Aux E)} {m r d₂ : ℕ} (c : Counts K s ω) (h : Codegree K d₂)
    (pb : ∀ ⦃Y⦄, Y ∈ K.blocks → P.blocks Y) (hp : P.p = K.p)
    (o : t.Occurs P y U W) (hr : r ∈ t.nodes) (hr0 : r ≠ 0) (off : ¬ t.Below r m)
    (clean : ∀ i ∈ t.nodes, t.Below r i → y.tag (t.link i) ≠ P.tag)
    (hc : cool K B (t.link r)) (ht : 0 ≤ y.weight (t.link r)) :
    (available K P t U r).card * (((1 - y.weight (t.link r)) / 2)^(s.m-1)) -
      ((t.support ∪ W).card : ℝ) * d₂ * price s.m ≤
      fiberMass pivot (q (system K) (draw E n)) (pool K B t m P U W y) (t.link r) := by
  have hx := (o.entry _ hr hr0).2.1.trans (hp.le.trans c.low)
  have h1 : y.weight (t.link r) ≤ 1 := by linarith
  refine pool_mass (draw E n) h pb (fun Y hY => (c.uniform Y hY).symm ▸ c.large)
    o hr hr0 off clean hc (pow_nonneg (by linarith) _)
    (pow_le_pow_left₀ (by linarith) (by linarith) _) ?_
  intro Y hY _
  obtain ⟨hb, _, hl, _⟩ := mem_filter.mp hY
  rw [event_price _ ht h1]
  change _ ≤ ((1-y.weight (t.link r))/2)^(Y.erase (t.link r)).card
  rw [card_erase_of_mem hl, c.uniform Y hb]

end
end Round2.Aux
