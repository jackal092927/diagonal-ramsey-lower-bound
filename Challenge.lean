module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup

/-!
# A diagonal Ramsey lower bound with a larger constant term

This file states the results of the formalization using only standard Mathlib notions:
simple graphs on `Fin n`, `SimpleGraph.CliqueFree`, the complement graph `Gᶜ`, the real
logarithm, exponential, square root and `π`, interval integrals, `Nat.floor` and `liminf` in
the extended reals.

A graph `G` on `Fin n` with `G.CliqueFree k ∧ Gᶜ.CliqueFree k` has no clique of size `k` and
no independent set of size `k`, so its existence shows `R(k, k) > n`.

For `0 < x` write
`N(x, k) = (√2 / e) · 2^(k/2) · (k + (log k)/2 + (log 2π)/2 - 2 + log x)`.
Spencer's 1975 bound is `R(k, k) ≥ (√2 / e + o(1)) k 2^(k/2)`. The results below
give lower bounds with explicit lower-order terms: for every fixed `x` with `0 < x < ξ`
one has `R(k, k) > N(x, k)` for all large `k`. Here
`C(x) = ∫₀¹ e^(-x t) dt`, `B(x) = ∫₀¹ C(x t) dt = ∫₀¹ ∫₀¹ e^(-x t u) du dt`, and
`ξ ≈ 0.426617` is the unique zero in `(0, 1)` of `log x + x B(x) + (1 - x) C(x)`.
The family statements take `0 < x` together with `log x + x B(x) + (1 - x) C(x) < 0`
as hypotheses; `family_condition_iff` shows that for `x > 0` this inequality is
equivalent to `x < ξ`.

* `xi_exists_unique` and `xi_bounds` characterize `ξ` and locate it numerically.
* `family_condition_iff` identifies the hypothesis of the family with `0 < x < ξ`.
* `diagonal_ramsey_fixed` and `diagonal_ramsey_fixed_R` give the case `x = 17/40`.
* `diagonal_ramsey_family` and `diagonal_ramsey_family_R` give every admissible `x`.
* `diagonal_ramsey_liminf` gives
  `liminf (e R(k) / (√2 · 2^(k/2)) - k - (log k)/2) ≥ (log 2π)/2 - 2 + log ξ`.

`R k` is defined below as the least `n` such that every graph on `n` vertices has a clique
of size `k` or an independent set of size `k`; `R_isLeast` confirms that this least element
exists.
-/

@[expose] public section

namespace DiagonalRamseyLower

open Real Filter

/-- The diagonal Ramsey number `R(k) = R(k, k)`: the least `n` such that every simple graph
on `n` vertices contains a clique of size `k` or an independent set of size `k`. Equivalently,
no graph `G` on `Fin n` has both `G` and its complement `Gᶜ` free of `k`-cliques. The set is
nonempty by Ramsey's theorem (see `R_isLeast`), so `sInf` is its least element. -/
noncomputable def R (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)}

/-- `R k` is the least `n` such that every simple graph on `n` vertices has a clique of
size `k` or an independent set of size `k`. In particular the defining set is nonempty. -/
theorem R_isLeast (k : ℕ) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)}
      (R k) := by
  sorry

/-- The constant `ξ`. With `C(x) = ∫₀¹ e^(-x t) dt` and
`B(x) = ∫₀¹ C(x t) dt = ∫₀¹ ∫₀¹ e^(-x t u) du dt`, the equation
`log x + x B(x) + (1 - x) C(x) = 0` has exactly one solution `x = ξ` in the open interval
`(0, 1)`. -/
theorem xi_exists_unique :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
        (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) = 0 := by
  sorry

/-- A numerical enclosure of `ξ`: `0.42661715923688 < ξ < 0.42661715923689`. -/
theorem xi_bounds (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0) :
    (0.42661715923688 : ℝ) < ξ ∧ ξ < 0.42661715923689 := by
  sorry

/-- The hypothesis of the family statements. If `ξ ∈ (0, 1)` solves
`log ξ + ξ B(ξ) + (1 - ξ) C(ξ) = 0`, then for every `x > 0` the inequality
`log x + x B(x) + (1 - x) C(x) < 0` holds exactly when `x < ξ`. -/
theorem family_condition_iff (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0)
    (x : ℝ) (hx : 0 < x) :
    log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
        (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0 ↔ x < ξ := by
  sorry

/-- **Fixed lower bound, graph form.** For all sufficiently large `k` there is a simple graph
on `⌊N⌋` vertices, where
`N = (√2 / e) · 2^(k/2) · (k + (log k)/2 + (log 2π)/2 - 2 + log(17/40))`,
with no clique of size `k` and no independent set of size `k`. -/
theorem diagonal_ramsey_fixed :
    ∃ K : ℕ, ∀ k ≥ K,
      ∃ G : SimpleGraph (Fin ⌊√2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17 / 40))⌋₊),
        G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  sorry

/-- **Fixed lower bound, Ramsey-number form.** For all sufficiently large `k`,
`R(k) > (√2 / e) · 2^(k/2) · (k + (log k)/2 + (log 2π)/2 - 2 + log(17/40))`. -/
theorem diagonal_ramsey_fixed_R :
    ∃ K : ℕ, ∀ k ≥ K,
      √2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17 / 40)) < (R k : ℝ) := by
  sorry

/-- **The family, graph form.** Let `x > 0` with `log x + x B(x) + (1 - x) C(x) < 0`, that is,
`0 < x < ξ`. For all sufficiently large `k` there is a simple graph on `⌊N⌋` vertices, where
`N = (√2 / e) · 2^(k/2) · (k + (log k)/2 + (log 2π)/2 - 2 + log x)`, with no clique of size
`k` and no independent set of size `k`. -/
theorem diagonal_ramsey_family (x : ℝ) (hx : 0 < x)
    (hxξ : log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
      (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      ∃ G : SimpleGraph (Fin ⌊√2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x)⌋₊),
        G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  sorry

/-- **The family, Ramsey-number form.** Let `x > 0` with
`log x + x B(x) + (1 - x) C(x) < 0`, that is, `0 < x < ξ`. For all sufficiently large `k`,
`R(k) > (√2 / e) · 2^(k/2) · (k + (log k)/2 + (log 2π)/2 - 2 + log x)`. -/
theorem diagonal_ramsey_family_R (x : ℝ) (hx : 0 < x)
    (hxξ : log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
      (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      √2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x) < (R k : ℝ) := by
  sorry

/-- **The liminf bound.** If `ξ ∈ (0, 1)` solves `log ξ + ξ B(ξ) + (1 - ξ) C(ξ) = 0` (it
exists and is unique by `xi_exists_unique`), then, in the extended reals,
`liminf_{k → ∞} (e R(k) / (√2 · 2^(k/2)) - k - (log k)/2) ≥ (log 2π)/2 - 2 + log ξ`. -/
theorem diagonal_ramsey_liminf (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0) :
    ((log (2 * π) / 2 - 2 + log ξ : ℝ) : EReal) ≤
      liminf (fun k : ℕ => ((exp 1 * (R k : ℝ) / (√2 * (2 : ℝ) ^ ((k : ℝ) / 2)) -
        (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop := by
  sorry

end DiagonalRamseyLower
