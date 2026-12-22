module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Round2
open Real MeasureTheory intervalIntegral
noncomputable section

def C (x : ℝ) := ∫ t : ℝ in 0..1, exp (-x * t)
def B (x : ℝ) := ∫ t : ℝ in 0..1, C (x * t)
def F (x : ℝ) := log x + x * B x + (1-x) * C x

@[fun_prop] theorem continuous_C : Continuous C := by
  unfold C
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t : ℝ => exp (-x * t)) (by unfold Function.uncurry; fun_prop) 0 1

@[fun_prop] theorem continuous_B : Continuous B := by
  unfold B
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t : ℝ => C (x * t)) (by unfold Function.uncurry; fun_prop) 0 1

theorem continuousAt_F {x : ℝ} (hx : 0 < x) : ContinuousAt F x := by
  unfold F
  fun_prop (disch := exact hx.ne')

theorem C_pos (x : ℝ) : 0 < C x := by
  exact integral_pos zero_lt_one (by fun_prop) (fun _ _ => (exp_pos _).le)
    ⟨1, ⟨zero_le_one, le_rfl⟩, exp_pos _⟩

theorem B_pos (x : ℝ) : 0 < B x := by
  exact integral_pos zero_lt_one (by fun_prop) (fun _ _ => (C_pos _).le)
    ⟨1, ⟨zero_le_one, le_rfl⟩, C_pos _⟩

theorem C_strict : StrictAnti C := by
  intro x y h
  unfold C
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop) (by fun_prop)
  · exact fun t ht => exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.le) ht.1.le)
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, exp_lt_exp.mpr (by simpa using h)⟩

theorem B_strict : StrictAnti B := by
  intro x y h
  unfold B
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop) (by fun_prop)
  · exact fun t ht => C_strict.antitone (mul_le_mul_of_nonneg_right h.le ht.1.le)
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, C_strict (by simpa using h)⟩

@[simp] theorem C_zero : C 0 = 1 := by simp [C]
@[simp] theorem B_zero : B 0 = 1 := by simp [B]

theorem xB (x : ℝ) : x * B x = ∫ t : ℝ in 0..x, C t := by
  simpa only [B, smul_eq_mul, mul_zero, mul_one] using
    (smul_integral_comp_mul_left (a := 0) (b := 1) C x)

/-- A depleted local degree must enter both the discount and the count. -/
theorem degree_discount (u : ℝ) {q : ℝ} (hq : q ≤ 1) : q * C (u*q) ≤ C u := by
  have h : q * C (u*q) = ∫ t : ℝ in 0..q, exp (-u * t) := by
    simpa only [C, smul_eq_mul, mul_zero, mul_one, neg_mul, mul_assoc] using
      (smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => exp (-u * t)) q)
  rw [h, C]
  have hc : Continuous (fun t => exp (-u * t)) := by fun_prop
  have he := integral_add_adjacent_intervals (hc.intervalIntegrable 0 q)
    (hc.intervalIntegrable q 1) (μ := volume)
  exact le_trans (le_add_of_nonneg_right
    (integral_nonneg hq (fun _ _ => (exp_pos _).le))) he.le

theorem C_loss {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : C x - C y ≤ y - x := by
  have hi (u : ℝ) : IntervalIntegrable (fun t => exp (-u * t)) volume 0 1 :=
    (show Continuous (fun t => exp (-u * t)) by fun_prop).intervalIntegrable _ _
  unfold C
  rw [← integral_sub (hi x) (hi y)]
  have h := integral_mono_on (μ := volume) zero_le_one ((hi x).sub (hi y))
    (g := fun _ => y - x) (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h
  apply h
  intro t ht
  have h0 := ht.1
  have e := one_sub_le_exp_neg ((y-x)*t)
  have e1 : exp (-x*t) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) h0)
  have ee : exp (-y*t) = exp (-x*t) * exp (-((y-x)*t)) := by
    rw [← exp_add]; congr 1; ring
  rw [ee]
  calc
    _ = exp (-x*t) * (1 - exp (-((y-x)*t))) := by ring
    _ ≤ exp (-x*t) * ((y-x)*t) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ ≤ 1 * ((y-x)*1) := mul_le_mul e1 (mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hxy))
        (mul_nonneg (sub_nonneg.mpr hxy) h0) zero_le_one
    _ = _ := by ring

theorem F_increasing : StrictMonoOn F (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have lx := hx.1
  have ly := hy.1
  have hy1 := hy.2
  have ld : y-x ≤ log y - log x := by
    have e := log_le_sub_one_of_pos (div_pos lx ly)
    rw [log_div lx.ne' ly.ne'] at e
    have h : x/y ≤ 1 + (x-y) := by
      rw [div_le_iff₀ ly]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hy1)]
    linarith
  have hb : (y-x)*C y ≤ y*B y - x*B x := by
    rw [xB y, xB x, ← integral_add_adjacent_intervals (continuous_C.intervalIntegrable 0 x)
      (continuous_C.intervalIntegrable x y), add_sub_cancel_left]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (integral_mono_on (μ := volume) hxy.le (f := fun _ => C y)
        (continuous_const.intervalIntegrable _ _) (continuous_C.intervalIntegrable x y)
        (fun _ ht => C_strict.antitone ht.2))
  have hd := mul_le_mul_of_nonneg_left (C_loss lx.le hxy.le) (sub_nonneg.mpr hx.2)
  unfold F
  linarith only [hd, hb, ld, mul_pos lx (sub_pos.mpr hxy)]

theorem root_unique : ∃! x, x ∈ Set.Ioo (0 : ℝ) 1 ∧ F x = 0 := by
  let a := exp (-2)
  have ha : 0 < a := exp_pos _
  have ha1 : a < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hF : F a < 0 := by
    have b : B a < 1 := (B_strict ha).trans_eq B_zero
    have c : C a < 1 := (C_strict ha).trans_eq C_zero
    have l : log a = -2 := log_exp _
    unfold F
    linarith [mul_lt_mul_of_pos_left b ha, mul_lt_mul_of_pos_left c (sub_pos.mpr ha1)]
  have h1 : 0 < F 1 := by simpa [F] using B_pos 1
  have cont : ContinuousOn F (Set.Icc a 1) :=
    fun x hx => (continuousAt_F (ha.trans_le hx.1)).continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ha1.le cont (show (0 : ℝ) ∈ Set.Icc (F a) (F 1)
    from ⟨hF.le, h1.le⟩)
  have h0 : 0 < x := ha.trans_le hx.1
  have ht : x < 1 := lt_of_le_of_ne hx.2 (fun e => h1.ne (he.symm.trans (congrArg F e)))
  refine ⟨x, ⟨⟨h0, ht⟩, he⟩, ?_⟩
  intro t h
  exact F_increasing.injOn ⟨h.1.1, h.1.2.le⟩ ⟨h0, ht.le⟩ (h.2.trans he.symm)

def xi := Classical.choose root_unique.exists

theorem xi_spec : xi ∈ Set.Ioo (0 : ℝ) 1 ∧ F xi = 0 :=
  Classical.choose_spec root_unique.exists

end
end Round2
