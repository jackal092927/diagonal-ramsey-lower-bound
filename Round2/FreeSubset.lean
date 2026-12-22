module

public import Round2.NullCases

@[expose] public section

/-! Finite exponential moments of the free positions of a dangerous system.
These upper bounds also apply to any subevent, without requiring a separate
measurability proof for that subevent. -/
namespace Round2
open Finset MeasureTheory ProbabilityTheory Real
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]
  {I W : Finset E} {pin A : Set (Data E)} {p : ℝ}

theorem off_pin (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (ha : MeasurableSet A) (la : Local I (fun w => w ∈ A)) (hd : Disjoint I W) :
    (cond (draw E n) pin).real A ≤ (draw E n).real A := by
  rw [ProbabilityTheory.cond,measureReal_def,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply ha,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((draw E n).real pin)⁻¹ * (draw E n).real (A ∩ pin) ≤ _
  rw [independent hd ha hp la hl,mul_comm ((draw E n).real A)]
  by_cases h : (draw E n).real pin = 0
  · rw [h,inv_zero,zero_mul]
    exact measureReal_nonneg
  rw [inv_mul_cancel_left₀ h]

namespace Rule
def cell (p : ℝ) (c : Bool) (free : Prop) : Set Datum :=
  if free then Set.univ ×ˢ (Set.Iic p ×ˢ Set.univ)
  else {c} ×ˢ (Set.Ioi p ×ˢ Set.univ)

theorem cell_meas (p : ℝ) (c : Bool) (f : Prop) : MeasurableSet (cell p c f) := by
  unfold cell
  split
  · exact MeasurableSet.univ.prod (measurableSet_Iic.prod MeasurableSet.univ)
  exact (measurableSet_singleton _).prod (measurableSet_Ioi.prod MeasurableSet.univ)

theorem cell_price (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Bool) (f : Prop) :
    (datumLaw n).real (cell p c f) = if f then p else (1-p)/2 := by
  unfold cell
  split
  · rw [datumLaw,measureReal_def,Measure.prod_prod,Measure.prod_prod,
      measure_univ,measure_univ,one_mul,mul_one,weightLaw,Measure.restrict_apply measurableSet_Iic,
      Set.inter_comm,Set.Ioc_inter_Iic,min_eq_right h1,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal h0]
  · exact Aux.cylinder_price (n := n) (⟨∅,(),c,p⟩ : Aux Unit) h0 h1

def cells (I T : Finset E) (p : ℝ) (c : E → Bool) :=
  Data.coords ⁻¹' ((I : Set E).pi fun e => cell p (c e) (e ∈ T))

omit [DecidableEq E] [Fintype E] in
theorem cells_meas (I T : Finset E) (p : ℝ) (c : E → Bool) :
    MeasurableSet (cells I T p c) :=
  (MeasurableSet.pi I.countable_toSet (fun _ _ => cell_meas _ _ _)).preimage coords_meas

omit [Fintype E] [DecidableEq E] in
theorem cells_local (I T : Finset E) (p : ℝ) (c : E → Bool) :
    Local I fun w => w ∈ cells I T p c := by
  intro w z a h e he
  have eq : z.coords e = w.coords e := by
    obtain ⟨x,y,j⟩ := a e he
    simp [Data.coords,x,y,j]
  rw [eq]
  exact h e he

theorem cells_price (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : E → Bool)
    {T : Finset E} (hT : T ⊆ I) :
    (draw E n).real (cells I T p c) = p^T.card * ((1-p)/2)^(I \ T).card := by
  rw [draw,map_measureReal_apply pack_meas (cells_meas _ _ _ _),cells,← Set.preimage_comp]
  change (Measure.pi fun _ : E => datumLaw n).real
    ((I : Set E).pi fun e => cell p (c e) (e ∈ T)) = _
  rw [measureReal_def,Measure.pi_pi_finset,ENNReal.toReal_prod,←prod_sdiff hT,mul_comm]
  simp only [← measureReal_def,cell_price h0 h1]
  exact congrArg₂ (fun a b : ℝ => a*b)
    ((prod_congr rfl fun i hi => if_pos hi).trans (prod_const _))
    ((prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2).trans (prod_const _))

end Rule
end
end Round2
