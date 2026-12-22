module

public import Round2.Catalog

@[expose] public section

namespace Round2
open Finset Packet Real
open scoped Classical
noncomputable section
namespace Catalog
variable {E : Type} {T : Catalog E} {a v : ℝ}

theorem total (ha : T.clean.mass ≤ a) (hv : T.dirty.mass ≤ v) :
    (T.all.forest true).mass ≤ exp (a+v) :=
  (forest_mass _).trans (exp_le_exp.mpr ((both_mass _ _).trans (add_le_add ha hv)))

theorem mixed_bound (ha : T.clean.mass ≤ a) (hv : T.dirty.mass ≤ v) :
    T.mixed.mass ≤ exp a * (exp v-1) :=
  (pair_mass _ _ _).trans (mul_le_mul ((forest_mass _).trans (exp_le_exp.mpr ha))
    ((positive_mass _).trans (sub_le_sub (exp_le_exp.mpr hv) le_rfl)) (nn _) (exp_pos _).le)

end Catalog

namespace Params
variable {u : Params} {p : Rates} {x ε : ℝ} {U : Finset u.E} {B : Finset (Aux u.E)}
  {v : u.E} {X Y : Finset u.E} {T : Catalog u.E}

def cleanCap (u : Params) (p : Rates) (B : Finset (Aux u.E)) (Y : Finset u.E) :=
  if u.regular B Y then p.goodA else p.broad

def dirtyCap (u : Params) (p : Rates) (B : Finset (Aux u.E)) (Y : Finset u.E) :=
  if u.regular B Y then p.v else p.broad

def bump (u : Params) (p : Rates) (B : Finset (Aux u.E)) (Y : Finset u.E) :=
  if ¬u.regular B Y then p.extra else 0

def Bounded (u : Params) (p : Rates) (B : Finset (Aux u.E)) (Y : Finset u.E) (T : Catalog u.E) :=
  T.clean.mass ≤ u.cleanCap p B Y ∧ T.dirty.mass ≤ u.dirtyCap p B Y

def discount (u : Params) (p : Rates) (B : Finset (Aux u.E)) (U : Finset u.E)
    (v : u.E) (Y : Finset u.E) :=
  u.branchPrice B U v Y 0 + u.branchPrice B U v Y u.f * (exp p.a-1)

theorem factor_nn (u : Params) (c : Cert x p) : 0 ≤ u.factor p :=
  div_nonneg c.zpos.le (by positivity)

theorem bump_nn (u : Params) (p : Rates) (B : Finset (Aux u.E)) (Y : Finset u.E) :
    0 ≤ u.bump p B Y := by
  unfold bump Rates.extra Rates.bonus
  split <;> positivity

theorem discount_nn (c : Cert x p) :
    0 ≤ u.discount p B U v Y :=
  add_nonneg (branch_nn ..) (mul_nonneg (branch_nn ..)
    (sub_nonneg.mpr (one_le_exp_iff.mpr c.apos.le)))

theorem all_bound (h : u.Bounded p B Y T) (c : Cert x p) :
    (T.all.forest true).mass ≤ exp (p.goodA+p.v) + u.bump p B Y := by
  obtain ⟨a,b⟩ := h
  unfold cleanCap at a
  unfold dirtyCap at b
  by_cases r : u.regular B Y
  · rw [if_pos r] at a b
    exact le_add_of_le_of_nonneg (Catalog.total a b) (bump_nn ..)
  · rw [if_neg r] at a b
    rw [bump,if_pos r,Rates.extra]
    exact le_add_of_nonneg_of_le (exp_pos _).le ((Catalog.total a b).trans
      (le_mul_of_one_le_left (exp_pos _).le (by linarith [c.bonus_ge])))

theorem clean_bound (h : u.Bounded p B Y T) (c : Cert x p) (b : u.BranchInputs p ε B U)
    (P : Test u.E) (col : Bool) (v : u.E) :
    (u.branch p U B P col v Y T).clean.mass ≤
      u.factor p * (u.discount p B U v Y + u.bump p B Y) := by
  have n := u.factor_nn c
  have f := u.branch_nn B U v Y u.f
  have a := u.branch_nn B U v Y 0
  have g : u.branchPrice B U v Y u.f ≤ p.bonus := (branch_le b.num B U v Y u.f).trans b.bonus.le
  have k : u.branchPrice B U v Y 0 ≤ p.bonus := (branch_le b.num B U v Y 0).trans b.bonus.le
  unfold branch
  dsimp only
  refine (both_mass _ _).trans ?_
  rw [point_mass _ (mul_nonneg n a)]
  refine (add_le_add le_rfl (send_mass _ _ (mul_nonneg n f))).trans ?_
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ n
  have l := h.1
  unfold cleanCap at l
  by_cases r : u.regular B Y
  · rw [if_pos r] at l
    refine le_add_of_le_of_nonneg (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ f)) (bump_nn ..)
    exact (positive_mass _).trans (sub_le_sub (exp_le_exp.mpr (l.trans c.goodA_lt.le)) le_rfl)
  · rw [if_neg r] at l
    rw [bump,if_pos r,Rates.extra]
    apply le_add_of_nonneg_of_le (discount_nn c)
    have m := (positive_mass _).trans (sub_le_sub (exp_le_exp.mpr l) le_rfl)
    refine (add_le_add k (mul_le_mul g m (nn _) (zero_le_one.trans c.bonus_ge))).trans ?_
    rw [show p.bonus + p.bonus * (exp p.broad-1) = p.bonus*exp p.broad by ring]
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (le_add_of_nonneg_right c.broad_pos.le))
      (exp_pos _).le (by linarith [c.bonus_ge])

theorem dirty_bound (h : u.Bounded p B Y T) (c : Cert x p)
    (P : Test u.E) (col : Bool) (v : u.E) (U : Finset u.E) :
    (u.branch p U B P col v Y T).dirty.mass ≤
      u.factor p * (p.activeStep + u.bump p B Y) := by
  have n := u.factor_nn c
  have q : 0 ≤ 1/(p.labels:ℝ) := by positivity
  unfold branch
  dsimp only
  refine (both_mass _ _).trans ((add_le_add (send_mass _ _ (mul_nonneg n q))
    (send_mass _ _ n)).trans ?_)
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ n
  obtain ⟨a,b⟩ := h
  unfold cleanCap at a
  unfold dirtyCap at b
  by_cases r : u.regular B Y
  · rw [if_pos r] at a b
    have d := a.trans c.goodA_lt.le
    apply le_add_of_le_of_nonneg _ (bump_nn ..)
    unfold Rates.activeStep
    rw [div_mul_eq_mul_div,one_mul]
    exact add_le_add (div_le_div_of_nonneg_right (Catalog.total d b) (by positivity))
      (Catalog.mixed_bound d b)
  · rw [if_neg r] at a b
    rw [bump,if_pos r,Rates.extra]
    have g := sub_nonneg.mpr (one_le_exp_iff.mpr c.vpos.le)
    have un : 1 ≤ (p.labels:ℝ) := Nat.one_le_cast.mpr (by have := c.tags; omega)
    apply le_add_of_nonneg_of_le (by unfold Rates.activeStep; positivity)
    have left := (mul_le_of_le_one_left (nn _) (one_div_le_one_div_of_le (by norm_num) un |>.trans
      (le_of_eq (one_div_one : (1:ℝ)/1 = 1)))).trans (Catalog.total a b)
    have right := (Catalog.mixed_bound a b).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) (exp_pos _).le)
    rw [← exp_add] at right
    nlinarith only [left,right,mul_nonneg (zero_le_one.trans c.bonus_ge)
      (exp_pos (p.broad+p.broad)).le]

end Params
end
end Round2
