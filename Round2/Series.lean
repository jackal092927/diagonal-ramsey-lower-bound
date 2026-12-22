module

public import Round2.Rates
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Round2
open Real Finset
noncomputable section

/-- Side children, excluding the continuation child on the protected path.
A concrete embedding fixes distinguishable child nodes. -/
theorem side_orders {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (s : I → Finset J) :
    Fintype.card ((i : I) → Fin (s i).card ≃ ↥(s i)) =
      ∏ i, (s i).card.factorial := by
  rw [Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  have e : Fin (s i).card ≃ ↥(s i) :=
    Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_equiv e, Fintype.card_fin]

theorem order_cancellation {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (s : I → Finset J) (w : ℝ) :
    (∑ _ : ((i : I) → Fin (s i).card ≃ ↥(s i)), w / ∏ i, ((s i).card.factorial : ℝ)) = w := by
  rw [sum_const, card_univ, side_orders, nsmul_eq_mul, Nat.cast_prod]
  exact mul_div_cancel₀ _ (by positivity)

def lists (n : ℕ) (w : ℝ) := ∑ i ∈ range (n+1), w^i / i.factorial

theorem lists_bounds (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    1 ≤ lists n w ∧ lists n w ≤ exp w := by
  constructor
  · have h := single_le_sum (s := range (n+1)) (f := fun i : ℕ => w^i / i.factorial)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ n))
    simpa [lists] using h
  · exact sum_le_exp_of_nonneg hw _

/-- Exact finite sums over independent ordered lists. Relaxing sibling
constraints is justified only after the valid embedding has been integrated. -/
theorem list_mass {I : Type} [Fintype I] (f : I → ℝ) (b : ℕ) :
    (∑ l : Fin b → I, (∏ i, f (l i)) / b.factorial) =
      (∑ i, f i)^b / b.factorial := by
  rw [← sum_div]
  congr 1
  simpa using (Fintype.prod_sum (fun _ : Fin b => f)).symm

structure Totals where
  clean : ℝ
  active : ℝ
  path : ℝ

def pathMax (p : Rates) := p.z * exp (p.a + p.v) / (1 - p.z * exp (p.a+p.v))

def under (p : Rates) (t : Totals) : Prop :=
  t.clean ∈ Set.Icc 0 p.a ∧ t.active ∈ Set.Icc 0 p.v ∧ t.path ∈ Set.Icc 0 (pathMax p)

/-- Truncate the side lists at n. In the second active term order clean and
active children separately, with at least one active child. The cap there is
per class. Dropping factors 1-1/R only increases these nonnegative sums. -/
def extend (p : Rates) (n : ℕ) (t : Totals) : Totals :=
  let all := lists n (t.clean + t.active)
  ⟨p.z*(p.β + p.c*(lists n t.clean-1)),
   p.z*(all/p.labels + lists n t.clean*(lists n t.active-1)),
   p.z*all*(1+t.path)⟩

variable {p : Rates} {x : ℝ}

theorem cert_step (s : Cert x p) (n : ℕ) {t : Totals} (h : under p t) :
    under p (extend p n t) := by
  obtain ⟨⟨hc, ha⟩, ⟨hj, hv⟩, ⟨hp, hm⟩⟩ := h
  have hz := s.pos.trans s.radius
  have hb := (mul_pos (exp_pos _) (B_pos _)).trans s.leaf
  have hci := (mul_pos (exp_pos _) (C_pos _)).trans s.internal
  have ⟨c1,c2⟩ := lists_bounds n hc
  have ⟨j1,j2⟩ := lists_bounds n hj
  have ⟨a1,a2⟩ := lists_bounds n (add_nonneg hc hj)
  have ca := c2.trans (exp_le_exp.mpr ha)
  have jv := j2.trans (exp_le_exp.mpr hv)
  have al := a2.trans (exp_le_exp.mpr (add_le_add ha hv))
  have c0 := zero_le_one.trans c1
  have a0 := zero_le_one.trans a1
  have c3 := sub_nonneg.mpr c1
  have j3 := sub_nonneg.mpr j1
  unfold under extend
  dsimp only
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub ca le_rfl) hci.le)) hz.le) s.clean.le
  · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hz.le) s.active.le
    · exact div_le_div_of_nonneg_right al (by positivity)
    · exact mul_le_mul ca (sub_le_sub jv le_rfl) j3 (exp_pos _).le
  · have ub := mul_le_mul (mul_le_mul_of_nonneg_left al hz.le) (add_le_add (le_refl (1 : ℝ)) hm)
      (by positivity) (by positivity)
    refine ub.trans (le_of_eq ?_)
    unfold pathMax
    have hd := (sub_pos.mpr s.path).ne'
    field_simp
    ring

def iterate (p : Rates) (n : ℕ) : ℕ → Totals
  | 0 => ⟨0,0,0⟩
  | h+1 => extend p n (iterate p n h)

theorem all_heights (s : Cert x p) (n h : ℕ) : under p (iterate p n h) := by
  induction h with
  | zero =>
    have hz := s.pos.trans s.radius
    exact ⟨⟨le_rfl, s.apos.le⟩, ⟨le_rfl, s.vpos.le⟩, le_rfl,
      div_nonneg (by positivity) (sub_nonneg.mpr s.path.le)⟩
  | succ h ih => exact cert_step s n ih

theorem fixed_heights (n h : ℕ) : (iterate fixed n h).path < 200 := by
  refine lt_of_le_of_lt (all_heights cert_fixed n h).2.2.2 ?_
  unfold pathMax
  rw [div_lt_iff₀ (sub_pos.mpr cert_fixed.path)]
  dsimp [fixed]
  linarith only [fixed_rates.2.2]

/-- No convergence of formal series is needed for a finite forbidden family. -/
theorem tail_charge {I : Type} (S : Finset I) (w : I → ℝ) (size : I → ℕ)
    {ρ z : ℝ} {h : ℕ} (hn : 0 ≤ ρ) (hl : ρ ≤ 1) (hz : 0 ≤ z)
    (hw : ∀ i ∈ S, 0 ≤ w i) (big : ∀ i ∈ S, h ≤ size i) :
    ∑ i ∈ S, w i * (ρ*z)^(size i) ≤ ρ^h * ∑ i ∈ S, w i * z^(size i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hn hl (big i hi))
    (mul_nonneg (hw i hi) (pow_nonneg hz _))

end
end Round2
