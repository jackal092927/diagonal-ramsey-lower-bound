module

public import Round2.CliqueLinks

@[expose] public section

namespace Round2
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Params
variable (u : Params)

def intensity := u.s.alpha * ((u.degreeMaximal:ℝ) * Aux.price u.s.m)

theorem scale_count (hd : 0 < u.degreeMaximal) (r : ℕ) :
    u.s.alpha * (r:ℝ) * Aux.price u.s.m = u.intensity * ((r:ℝ)/u.degreeMaximal) := by
  unfold intensity
  field_simp

theorem clique_leaf (b : u.Numeric) (hd : 0 < u.degreeMaximal) (U : Finset u.E) (v : u.E) :
    (∑ Y ∈ u.options U v, u.attachmentPrice U v Y 0) / u.degreeMaximal ≤
      exp (u.s.alpha*u.s.tau) * (B u.intensity + 1/u.degreeMaximal) := by
  have h0 : 0 ≤ u.intensity :=
    mul_nonneg b.slack.positive (by unfold Aux.price; positivity)
  have le := leaf_sum (u.options U v) u.rank u.rank_injective h0 (m := u.s.m) hd
    (u.options_le (by have := b.large; omega) U v)
  unfold attachmentPrice
  simp only [nominal,if_true,Nat.sub_zero,u.scale_count hd]
  rw [← Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left le (exp_pos _).le

theorem clique_internal (b : u.Numeric) (hd : 0 < u.degreeMaximal) (U : Finset u.E) (v : u.E)
    {a : ℕ} (ha : 1 ≤ a) (haf : a ≤ u.f) (hf : u.f < u.s.m) :
    (∑ Y ∈ u.options U v, u.attachmentPrice U v Y a) / u.degreeMaximal ≤
      exp (u.s.alpha*u.s.tau) * (C u.intensity +
        u.intensity * u.f / (exp 1 * ((u.s.m:ℝ)-u.f))) := by
  have h0 : 0 ≤ u.intensity :=
    mul_nonneg b.slack.positive (by unfold Aux.price; positivity)
  have hq : (u.options U v).card / (u.degreeMaximal:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr
      (u.options_le (by have := b.large; omega) U v)) (by positivity)⟩
  have le := branch_average h0 hq ha haf hf
  unfold attachmentPrice
  simp only [nominal,if_neg (Nat.ne_of_gt ha),u.scale_count hd,sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left le (exp_pos _).le)
  ring

end Params

namespace Standard

/-- Sum the actual finite collection of eligible attachments at a fixed
incoming variable, uniformly over the set of retained graph edges. -/
theorem clique_attachment {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ (U : Finset u.E) (v : u.E) (a : ℕ), a ≤ u.f →
        (∑ Y ∈ u.options U v, u.attachmentPrice U v Y a) / u.degreeMaximal +
          2 / √(k:ℝ) < (if a = 0 then p.β else p.c) := by
  filter_upwards [numeric c,k_le_threshold x,attachment c,half_arity] with k b hN atch ha
  intro u U v a hf
  have hd : 0 < u.degreeMaximal :=
    Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_floor hN) 2)
  have small : u.f < u.s.m := by
    have hh : 2*u.f ≤ u.s.m := ha
    have large : 2 ≤ u.s.m := (u.counts b).large
    omega
  split
  · subst a
    exact lt_of_le_of_lt (add_le_add_left (u.clique_leaf b hd U v) _) atch.1
  · exact lt_of_le_of_lt (add_le_add_left (u.clique_internal b hd U v
      (Nat.one_le_iff_ne_zero.mpr ‹_›) hf small) _) atch.2

end Standard
end
end Round2
