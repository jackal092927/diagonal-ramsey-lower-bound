module

public import Round2.SideBound

@[expose] public section

namespace Round2.Params
open Finset Packet Real
open scoped Classical
noncomputable section
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U X W : Finset u.E} {r : ℝ}

theorem context_sum {α : Type} (c : Cert x p) (e : p.Margin ε)
    (b : u.BranchInputs p ε B U) (hr : 0 ≤ r)
    (S : Finset u.E) (R : u.E → Finset u.E → Packet α)
    (le : ∀ v ∈ S, ∀ Y ∈ u.options U v,
      (R v Y).mass ≤ r * ((exp (p.goodA+p.v) + u.bump p B Y) * (1+pathMax p))) :
    (pick S fun v => pick (u.options U v) (R v)).mass ≤
      (S.card:ℝ) * (r * (u.degreeMaximal * exp (p.a+p.v) * (1+pathMax p))) := by
  refine (pick₂_mass S _ R _ le).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (context_cost c e b v) hr

theorem path_bound (c : Cert x p) (e : p.Margin ε) (b : u.BranchInputs p ε B U)
    (P : Test u.E) (h n : ℕ) (hx : X ∈ u.K.blocks) (col : Bool) :
    (u.path p U B P h n X col).mass ≤ 1+pathMax p := by
  induction n generalizing X col with
  | zero =>
    rw [path,point_mass _ zero_le_one]
    exact le_add_of_nonneg_right c.pathMax_nn
  | succ n ih =>
    rw [path]
    refine (both_mass _ _).trans ?_
    rw [point_mass _ zero_le_one]
    apply add_le_add le_rfl
    refine (context_sum c e b (u.factor_nn c) X (fun v Y =>
      u.joinPath p (u.factor p) v (((u.sides p U B P h Y (!col)).all.forest true).pair
        (u.path p U B P h n Y (!col)) (Stamp.combine P Y (!col) {v}))) ?_).trans ?_
    · intro v _ Y hy
      have g := (mem_filter.mp hy).1
      exact (joinPath_bound c (u.factor_nn c) v _).trans (mul_le_mul_of_nonneg_left
        ((pair_mass _ _ _).trans (mul_le_mul (all_bound (sides_bound c e b P h g _) c)
          (ih g _) (nn _) (add_nonneg (exp_pos _).le (bump_nn ..)))) (u.factor_nn c))
    · rw [(u.counts b.num).uniform _ hx]
      refine le_trans ?_ c.path_eq.le
      conv_rhs => rw [← b.factor_eq]
      exact le_of_eq (by ring)

theorem marked_bound (c : Cert x p) (e : p.Margin ε) (b : u.BranchInputs p ε B U)
    (P : Test u.E) (h : ℕ) (W : Finset u.E) (col : Bool) :
    (u.marked p U B P W h col).mass ≤ W.card * pathMax p := by
  have hr := div_nonneg c.zpos.le (Nat.cast_nonneg (α := ℝ) u.degreeMaximal)
  unfold marked
  refine le_trans (b := (W.card:ℝ) * ((p.z/u.degreeMaximal) *
    (u.degreeMaximal * exp (p.a+p.v) * (1+pathMax p)))) ?_ ?_
  · apply context_sum c e b hr
    intro v _ Y hy
    have g := (mem_filter.mp hy).1
    exact (send_mass _ _ hr).trans (mul_le_mul_of_nonneg_left ((pair_mass _ _ _).trans
      (mul_le_mul (all_bound (sides_bound c e b P h g _) c) (path_bound c e b P h h g _)
        (nn _) (add_nonneg (exp_pos _).le (bump_nn ..)))) hr)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ c.path_eq.le
    have hd := Nat.cast_pos (α := ℝ) |>.mpr b.degree
    exact le_of_eq (by field_simp)

theorem library_bound (c : Cert x p) (e : p.Margin ε) (b : u.BranchInputs p ε B U)
    (P : Test u.E) (h : ℕ) (hw : W.card ≤ u.s.m) :
    (u.library p U B P W h).mass ≤ 2 * (u.s.m:ℝ) * pathMax p := by
  refine (pick_mass _ _).trans ((sum_le_sum (fun col _ => marked_bound c e b P h W col)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (by norm_num))
    c.pathMax_nn

end
end Round2.Params
