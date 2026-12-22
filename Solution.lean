module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup
public import Round2

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem below has the name and type of the corresponding declaration in
`Challenge.lean`. The proofs translate the final theorems of the library `Round2`
(`Round2/Ramsey.lean`) into the Mathlib vocabulary of the Challenge:

* `Round2.R` is defined with `Nat.find`; `Bridge.R_eq` shows that it equals the `sInf`
  definition `R` below, using `Round2.R_least`.
* The library states graph witnesses with `IsNClique` and `IsNIndepSet`; `Bridge.witness_iff`
  converts them to `CliqueFree` for the graph and its complement.
* The library states the family for `0 < x < Round2.xi`; `Bridge.lt_xi` shows that
  `0 < x` and `Round2.F x < 0` imply `x < Round2.xi`, since `Round2.F` is increasing on
  `(0, 1]` and positive on `[1, ∞)`.
* The liminf statement identifies any zero of `Round2.F` in `(0, 1)` with `Round2.xi` by
  `Round2.root_unique`.
-/

@[expose] public section

namespace DiagonalRamseyLower

open Real Filter

/-- The diagonal Ramsey number, with the same definition as in `Challenge.lean`. -/
noncomputable def R (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)}

namespace Bridge

theorem witness_iff {k n : ℕ} (G : SimpleGraph (Fin n)) :
    ((∀ X, ¬ G.IsNClique k X) ∧ (∀ X, ¬ G.IsNIndepSet k X)) ↔
      (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  simp only [SimpleGraph.CliqueFree, SimpleGraph.isNClique_compl]

theorem forces_iff {k n : ℕ} (G : SimpleGraph (Fin n)) :
    ((∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet k X)) ↔
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  rw [← witness_iff]
  simp only [not_and_or, not_forall, not_not]

theorem set_eq (k : ℕ) :
    {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} =
      {n | Round2.Forces k n} := by
  ext n
  simp only [Set.mem_ofPred_eq, Round2.Forces, forces_iff]

theorem R_eq (k : ℕ) : R k = Round2.R k := by
  unfold R
  rw [set_eq]
  exact (Round2.R_least k).csInf_eq

theorem C_le_B {x : ℝ} (hx : 0 ≤ x) : Round2.C x ≤ Round2.B x := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (f := fun _ => Round2.C x) (g := fun t => Round2.C (x * t))
    (continuous_const.intervalIntegrable _ _)
    ((Round2.continuous_C.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (fun t ht => Round2.C_strict.antitone (mul_le_of_le_one_right hx ht.2))
  have e : (∫ _ in (0 : ℝ)..1, Round2.C x) = Round2.C x := by simp
  rw [e] at h
  exact h

theorem F_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Round2.F x := by
  have h0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  have hl := Real.log_nonneg hx
  have hb := mul_le_mul_of_nonneg_left (C_le_B h0) h0
  have hc := Round2.C_pos x
  have e : Round2.F x = log x + (x * Round2.B x - x * Round2.C x) + Round2.C x := by
    unfold Round2.F
    ring
  rw [e]
  linarith

theorem lt_xi {x : ℝ} (hx : 0 < x) (hF : Round2.F x < 0) : x < Round2.xi := by
  obtain ⟨⟨h0, h1⟩, hz⟩ := Round2.xi_spec
  refine lt_of_not_ge fun hle => ?_
  rcases le_or_gt 1 x with h | h
  · exact absurd hF (not_lt.mpr (F_pos h).le)
  · have := Round2.F_increasing.monotoneOn ⟨h0, h1.le⟩ ⟨hx, h.le⟩ hle
    linarith

theorem eq_xi {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hξ0 : Round2.F ξ = 0) : ξ = Round2.xi :=
  Round2.root_unique.unique ⟨hξ, hξ0⟩ Round2.xi_spec

end Bridge

theorem R_isLeast (k : ℕ) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)}
      (R k) := by
  rw [Bridge.set_eq, Bridge.R_eq]
  exact Round2.R_least k

theorem xi_exists_unique :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
        (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) = 0 :=
  Round2.root_unique

theorem xi_bounds (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0) :
    (0.42661715923688 : ℝ) < ξ ∧ ξ < 0.42661715923689 := by
  rw [Bridge.eq_xi hξ hξ0]
  exact Round2.Enclosure.xi_interval

theorem family_condition_iff (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0)
    (x : ℝ) (hx : 0 < x) :
    log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
        (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0 ↔ x < ξ := by
  rw [Bridge.eq_xi hξ hξ0]
  constructor
  · exact Bridge.lt_xi hx
  · intro h
    obtain ⟨⟨h0, h1⟩, hz⟩ := Round2.xi_spec
    have hlt := Round2.F_increasing ⟨hx, (h.trans h1).le⟩ ⟨h0, h1.le⟩ h
    show Round2.F x < 0
    linarith

theorem diagonal_ramsey_fixed :
    ∃ K : ℕ, ∀ k ≥ K,
      ∃ G : SimpleGraph (Fin ⌊√2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17 / 40))⌋₊),
        G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp Round2.diagonal_ramsey_graphs
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨G, hG⟩ := hK k hk
  exact ⟨G, (Bridge.witness_iff G).mp hG⟩

theorem diagonal_ramsey_fixed_R :
    ∃ K : ℕ, ∀ k ≥ K,
      √2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log (17 / 40)) < (R k : ℝ) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp Round2.diagonal_ramsey_fixed
  refine ⟨K, fun k hk => ?_⟩
  rw [Bridge.R_eq]
  exact hK k hk

theorem diagonal_ramsey_family (x : ℝ) (hx : 0 < x)
    (hxξ : log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
      (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      ∃ G : SimpleGraph (Fin ⌊√2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x)⌋₊),
        G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  have hxi := Bridge.lt_xi hx hxξ
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Round2.diagonal_ramsey_graphs_family x hx hxi)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨G, hG⟩ := hK k hk
  exact ⟨G, (Bridge.witness_iff G).mp hG⟩

theorem diagonal_ramsey_family_R (x : ℝ) (hx : 0 < x)
    (hxξ : log x + x * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(x * t) * u)) +
      (1 - x) * (∫ t in (0 : ℝ)..1, exp (-x * t)) < 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      √2 / exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2 + log x) < (R k : ℝ) := by
  have hxi := Bridge.lt_xi hx hxξ
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Round2.diagonal_ramsey_family x hx hxi)
  refine ⟨K, fun k hk => ?_⟩
  rw [Bridge.R_eq]
  exact hK k hk

theorem diagonal_ramsey_liminf (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ0 : log ξ + ξ * (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, exp (-(ξ * t) * u)) +
      (1 - ξ) * (∫ t in (0 : ℝ)..1, exp (-ξ * t)) = 0) :
    ((log (2 * π) / 2 - 2 + log ξ : ℝ) : EReal) ≤
      liminf (fun k : ℕ => ((exp 1 * (R k : ℝ) / (√2 * (2 : ℝ) ^ ((k : ℝ) / 2)) -
        (k : ℝ) - log k / 2 : ℝ) : EReal)) atTop := by
  have hR : R = Round2.R := funext Bridge.R_eq
  rw [Bridge.eq_xi hξ hξ0, hR]
  exact Round2.diagonal_ramsey_liminf

end DiagonalRamseyLower
