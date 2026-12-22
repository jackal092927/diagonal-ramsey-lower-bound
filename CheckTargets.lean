module

public import Round2

/-!
Standalone statement checks. Each ascription is checked by Lean against
an existing declaration. The final results have no counting hypotheses.
This file adds no theorem to the library.
-/
open Real Filter Round2
set_option pp.fullNames true
set_option autoImplicit false

#check (show ∀ k : ℕ, IsLeast
  {n : ℕ | ∀ G : SimpleGraph (Fin n),
    (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet k X)}
  (Round2.R k) from Round2.R_least)

#check (show ∀ x : ℝ,
  (∀ᶠ k : ℕ in atTop,
    (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x) < (Round2.R k : ℝ)) ↔
  (∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin ⌊(√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x)⌋₊),
      (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X))
  from Round2.lower_iff_colorings)

#check (show ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
    log x + x * (∫ t : ℝ in 0..1, ∫ u : ℝ in 0..1, exp (-(x*t) * u)) +
    (1-x) * (∫ t : ℝ in 0..1, exp (-x*t)) = 0
  from Round2.root_unique)

#check (show Round2.xi ∈ Set.Ioo (0 : ℝ) 1 ∧
    log Round2.xi + Round2.xi * (∫ t : ℝ in 0..1, ∫ u : ℝ in 0..1, exp (-(Round2.xi*t) * u)) +
    (1-Round2.xi) * (∫ t : ℝ in 0..1, exp (-Round2.xi*t)) = 0
  from Round2.xi_spec)

#check (show 0.42661715923688 < Round2.xi ∧ Round2.xi < 0.42661715923689
  from Round2.Enclosure.xi_interval)

#check (show 0.14813174949 < 1 + log Round2.xi ∧ 1 + log Round2.xi < 0.14813174950
  from Round2.Enclosure.gain_interval)

#check (show ∀ᶠ k : ℕ in atTop,
    (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17/40)) < (Round2.R k : ℝ)
  from Round2.diagonal_ramsey_fixed)

#check (show ∀ x : ℝ, 0 < x → x < Round2.xi → ∀ᶠ k : ℕ in atTop,
    (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x) < (Round2.R k : ℝ)
  from Round2.diagonal_ramsey_family)

#check (show ((log (2 * π) / 2 - 2 + log Round2.xi : ℝ) : EReal) ≤
    liminf (fun k : ℕ => ((exp 1 * (Round2.R k : ℝ) / (√2 * (2 : ℝ)^((k : ℝ)/2)) -
      (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop
  from Round2.diagonal_ramsey_liminf)

#check (show ((log (2 * π) / 2 - 3 + (1 + log Round2.xi) : ℝ) : EReal) ≤
    liminf (fun k : ℕ => ((exp 1 * (Round2.R k : ℝ) / (√2 * (2 : ℝ)^((k : ℝ)/2)) -
      (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop
  from Round2.equation_14)

#check (show ∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin ⌊(√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17/40))⌋₊),
      (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X)
  from Round2.diagonal_ramsey_graphs)

#check (show ∀ x : ℝ, 0 < x → x < Round2.xi → ∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin ⌊(√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x)⌋₊),
      (∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X)
  from Round2.diagonal_ramsey_graphs_family)

#check (show ∀ᶠ k : ℕ in atTop,
    (√2 / exp 1) * (2 : ℝ)^((k : ℝ)/2) *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log 0.42661715923688) < (Round2.R k : ℝ)
  from Round2.decimal_lower)

#print axioms Round2.R_least
#print axioms Round2.lower_iff_colorings
#print axioms Round2.root_unique
#print axioms Round2.xi_spec
#print axioms Round2.Enclosure.xi_interval
#print axioms Round2.Enclosure.gain_interval
#print axioms Round2.Standard.marked_estimate
#print axioms Round2.Standard.count_estimate
#print axioms Round2.Standard.estimate_D
#print axioms Round2.Standard.lower_of_cert
#print axioms Round2.fixed_lower
#print axioms Round2.family_lower
#print axioms Round2.limit_lower
#print axioms Round2.diagonal_ramsey_fixed
#print axioms Round2.diagonal_ramsey_family
#print axioms Round2.diagonal_ramsey_liminf
#print axioms Round2.equation_14
#print axioms Round2.diagonal_ramsey_graphs
#print axioms Round2.diagonal_ramsey_graphs_family
#print axioms Round2.decimal_lower
