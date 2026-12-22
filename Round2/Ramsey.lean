module

public import Round2.MarkedBound
public import Round2.Enclosure

@[expose] public section

/-! The diagonal lower bounds. The fixed theorem uses the explicit rate
certificate. For the family the choice of rates can depend on x. The endpoint
occurs only in the limit statement. -/
namespace Round2
open Filter Real

/-- The fixed case, with no rate or counting assumptions. -/
theorem fixed_lower : FixedClaim :=
  Standard.lower_of_cert cert_fixed

/-- Every fixed positive parameter below the unique zero. -/
theorem family_lower : FamilyClaim := by
  intro x hx hxi
  obtain ⟨p,c⟩ := cert_exists hx hxi
  exact Standard.lower_of_cert c

/-- Equation (14) in the extended reals. -/
theorem limit_lower : LimitClaim := family_to_limit family_lower

theorem diagonal_ramsey_fixed :
    ∀ᶠ k : ℕ in atTop, (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17/40)) < (R k : ℝ) :=
  fixed_lower

theorem diagonal_ramsey_family :
    ∀ x : ℝ, 0 < x → x < xi → ∀ᶠ k : ℕ in atTop, (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x) < (R k : ℝ) :=
  family_lower

theorem diagonal_ramsey_liminf :
    ((log (2 * π) / 2 - 2 + log xi : ℝ) : EReal) ≤
      liminf (fun k : ℕ => ((exp 1 * (R k : ℝ) / (√2 * (2 : ℝ)^((k : ℝ)/2)) -
        (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop :=
  limit_lower

/-- Equation (14), with the gain grouped as in the manuscript. -/
theorem equation_14 :
    ((log (2 * π) / 2 - 3 + (1 + log xi) : ℝ) : EReal) ≤
      liminf (fun k : ℕ => ((exp 1 * (R k : ℝ) / (√2 * (2 : ℝ)^((k : ℝ)/2)) -
        (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop := by
  rw [show log (2 * π) / 2 - 3 + (1 + log xi) = log (2 * π) / 2 - 2 + log xi by ring]
  exact diagonal_ramsey_liminf

/-- A direct statement with only the ordinary graph predicates in the conclusion. -/
theorem diagonal_ramsey_graphs :
    ∀ᶠ k : ℕ in atTop,
      ∃ G : SimpleGraph (Fin ⌊(√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
        ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17/40))⌋₊),
        (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X) :=
  (lower_iff_colorings _).mp fixed_lower

theorem diagonal_ramsey_graphs_family (x : ℝ) (hx : 0 < x) (hxi : x < xi) :
    ∀ᶠ k : ℕ in atTop,
      ∃ G : SimpleGraph (Fin ⌊threshold x k⌋₊),
        (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X) :=
  (lower_iff_colorings x).mp (family_lower x hx hxi)

/-- An explicit member of the family, using the lower endpoint of the enclosure. -/
theorem decimal_lower : Lower 0.42661715923688 :=
  family_lower _ (by norm_num) Enclosure.xi_interval.1

end Round2
