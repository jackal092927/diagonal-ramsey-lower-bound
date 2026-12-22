module

public import Round2.Crowding

@[expose] public section

namespace Round2
open Finset Filter Real Topology
open scoped Classical
noncomputable section

namespace Params
variable {u : Params} {B : Finset (Aux u.E)} {U W : Finset u.E} {pin : Set (Data u.E)}

theorem old_cap (h : u.Scenario U W B pin) : (B.image Aux.pivot).card ≤ u.s.cap := by
  rcases h with ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,le,_⟩
  · simp
  · exact le

def Rare (u : Params) (B : Finset (Aux u.E)) (U : Finset u.E) (ε : ℝ) : Prop :=
  ∀ e, (((u.options U e).filter (fun Y => ¬u.regular B Y)).card:ℝ) ≤ ε * u.degreeMaximal

end Params

namespace Standard
variable {m k n : ℕ}

theorem crowd_fraction {C N : ℕ} (mp : 0 < (m:ℝ)) (np : 0 < (n:ℝ))
    (le : C*(degreeMax n m+1) ≤ 4*N) (hn : N ≤ cap n m) :
    (C:ℝ) ≤ 2*n/(m:ℝ)^3 := by
  have a : (C:ℝ)*((n:ℝ)/(m:ℝ)^10) ≤ 4*((n:ℝ)^2/(2*(m:ℝ)^13)) := by
    have f : (n:ℝ)/(m:ℝ)^10 ≤ (↑(degreeMax n m+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    refine (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)).trans ?_
    have g : (N:ℝ) ≤ (n:ℝ)^2/(2*(m:ℝ)^13) :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast le
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)/(m:ℝ)^10 by positivity)
  refine a.trans ?_
  exact le_of_eq (by field_simp; ring)

theorem regular_width (hk : 9 ≤ k) :
    2*(k:ℝ) ≤ (k.choose 2:ℝ)*(2/√(k:ℝ)) := by
  have h : 9 ≤ (k:ℝ) := by exact_mod_cast hk
  have l : 2*√(k:ℝ) ≤ (k:ℝ)-1 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k),Real.sqrt_nonneg (k:ℝ),
      sq_nonneg (√(k:ℝ)-2)]
  rw [Nat.cast_choose_two]
  have kp : 0 < (k:ℝ) := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) k)]

theorem rare_eventually {x ε : ℝ} {p : Rates} (c : Cert x p) (he : 0 < ε) :
    ∀ᶠ k in atTop, let u := params x p k
      ∀ U W B pin, u.Scenario U W B pin → u.Rare B U ε := by
  have lim : Tendsto (fun k : ℕ => 2 / (k.choose 2 : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp size_limit)
  filter_upwards [numeric c,k_le_threshold x,lim.eventually_lt_const he,eventually_ge_atTop 9]
    with k b hn small hk
  intro u U W B pin scenario e
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have np : 0 < (u.n:ℝ) := kp.trans_le (Nat.cast_le.mpr (Nat.le_floor hn))
  have mm : (k:ℝ) ≤ u.s.m := (size_bounds (by omega : 3 ≤ k)).1
  have mp := kp.trans_le mm
  have d : (u.crowded B).card * (degreeMax u.n u.s.m+1) ≤ 4*(B.image Aux.pivot).card :=
    u.crowded_size B
  have f := crowd_fraction mp np d (Params.old_cap scenario)
  have r : (u.d₂:ℝ) ≤ u.degreeMaximal * ((k:ℝ)/u.n) := by
    have a := Edge.ratio (by decide : 2 ≤ 3) (show 3 ≤ k by omega) (show k ≤ u.n from Nat.le_floor hn)
    rw [show 3-2 = (1:ℕ) by decide,pow_one] at a
    exact a
  refine (Nat.cast_le.mpr (Params.irregular_count b (regular_width hk) B U e)).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul f r (Nat.cast_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2/(u.s.m:ℝ)^2 ≤ ε from small.le)
    (Nat.cast_nonneg (α := ℝ) u.degreeMaximal))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left mm (Nat.cast_nonneg (α := ℝ) u.degreeMaximal)]

end Standard
end
end Round2
