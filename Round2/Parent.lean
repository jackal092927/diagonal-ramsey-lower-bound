module

public import Round2.CliqueAverage

@[expose] public section

namespace Round2
open Finset Real Filter MeasureTheory
open scoped Classical
noncomputable section

namespace Aux.Marking

theorem uncharged {E : Type} [DecidableEq E] {d : Marking E} {i : ℕ}
    (h : d.tree.link i ∉ d.Q) (s : Scale) (n : ℕ) :
    d.attachmentCost s n i = (tagLaw n).real (d.tagSet i) := by
  simp [attachmentCost,bonus,rate,h,averaged,intervalIntegral.integral_const]

end Aux.Marking

namespace Params
variable (u : Params)

/-- Sufficient regularity of the parent for averaging clean branch costs. -/
def regular (B : Finset (Aux u.E)) (X : Finset u.E) :=
  ((X.filter (fun v => ¬ Aux.cool u.K B v)).card : ℝ) ≤ (X.card:ℝ) * (2/√(u.k:ℝ))

def branchPrice (B : Finset (Aux u.E)) (U : Finset u.E) (v : u.E) (Y : Finset u.E)
    (a : ℕ) := if Aux.cool u.K B v then u.attachmentPrice U v Y a else 1

theorem parent_average (hk : 2 ≤ u.k) (hd : 0 < u.degreeMaximal)
    (B : Finset (Aux u.E)) (U X : Finset u.E) (reg : u.regular B X)
    (a : ℕ) (r : ℝ)
    (cost : ∀ v, (∑ Y ∈ u.options U v, u.attachmentPrice U v Y a) / u.degreeMaximal +
      2 / √(u.k:ℝ) < r) :
    (∑ v ∈ X, ∑ Y ∈ u.options U v, u.branchPrice B U v Y a) ≤
      X.card * (u.degreeMaximal:ℝ) * r := by
  let d : ℝ := u.degreeMaximal
  let e := 2 / √(u.k:ℝ)
  have dp : 0 < d := Nat.cast_pos.mpr hd
  have aux (v : u.E) :
      (∑ Y ∈ u.options U v, u.branchPrice B U v Y a) ≤
        (r-e)*d + (if ¬ Aux.cool u.K B v then d else 0) := by
    have le : (∑ Y ∈ u.options U v, u.attachmentPrice U v Y a) ≤ (r-e)*d :=
      ((div_lt_iff₀ dp).mp (lt_sub_iff_add_lt.mpr (cost v))).le
    by_cases h : Aux.cool u.K B v
    · simpa [branchPrice,h] using le
    have nonneg : 0 ≤ (r-e)*d := by
      refine le_trans (sum_nonneg ?_) le
      intro Y _
      unfold attachmentPrice averaged
      exact mul_nonneg (exp_pos _).le
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le)
    have hopt : ((u.options U v).card:ℝ) ≤ d := Nat.cast_le.mpr (u.options_le hk U v)
    simp only [branchPrice,if_neg h,if_pos h,sum_const,nsmul_eq_mul,mul_one]
    exact hopt.trans (le_add_of_nonneg_left nonneg)
  refine (sum_le_sum fun i _ => aux i).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_right reg dp.le
  change (X.card:ℝ) * ((r-e)*d) + _ ≤ X.card * d * r
  refine (add_le_add (le_refl _) b).trans (le_of_eq ?_)
  unfold e
  ring

end Params

namespace Standard

theorem regular_parent {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ B U X, X ∈ u.K.blocks → u.regular B X → ∀ a ≤ u.f,
        (∑ v ∈ X, ∑ Y ∈ u.options U v, u.branchPrice B U v Y a) ≤
          u.s.m * (u.degreeMaximal:ℝ) * (if a = 0 then p.β else p.c) := by
  filter_upwards [numeric c,k_le_threshold x,clique_attachment c] with k b hN h
  intro u B U X hx reg a ha
  have hd : 0 < u.degreeMaximal :=
    Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_floor hN) 2)
  have large : 2 ≤ u.k := (show 2 ≤ 4 by decide).trans b.large
  rw [← (u.counts b).uniform _ hx]
  exact u.parent_average large hd B U X reg a _ (fun v => h U v a ha)

end Standard
end
end Round2
