module

public import Round2.PathCover

@[expose] public section

namespace Round2.Params
open Finset Packet Real
open scoped Classical
noncomputable section
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E}

def radius (u : Params) (p : Rates) :=
  u.degreeMaximal * Aux.price u.s.m * exp (2 / (u.s.m:ℝ)) / p.z

def penalty (d : Aux.Marking u.E) :=
  (1-d.rootThreshold)^(d.tree.group 0).card

theorem scale_factor (b : u.BranchInputs p ε B U) (c : Cert x p) :
    u.radius p * u.factor p = Aux.price u.s.m * exp (2 / (u.s.m:ℝ)) * (1/(u.s.m:ℝ)) := by
  have dp := Nat.cast_pos (α := ℝ) |>.mpr b.degree
  have mp := Nat.cast_pos (α := ℝ) |>.mpr ((show 0 < 2 by decide).trans_le (u.counts b.num).large)
  have hp := c.zpos
  unfold radius factor
  field_simp

theorem treeFee_nn (u : Params) (c : Cert x p) (d : Aux.Marking u.E) :
    0 ≤ u.treeFee p d := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => u.fee_nn c _ _)

namespace Frame
variable (f : u.Frame B U W d w) (b : u.BranchInputs p ε B U) (c : Cert x p)
include f

theorem fee_expand (p : Rates) :
    u.treeFee p d = u.s.m * ((u.factor p)^d.tree.nodes.card *
      ∏ j ∈ d.tree.nodes.erase 0, d.attachmentCost u.s u.labels j) := by
  unfold treeFee fee
  rw [prod_mul_distrib,prod_const]
  congr 2
  rw [← mul_prod_erase _ _ f.occ.root,if_pos rfl,one_mul]
  exact prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1

theorem positive_size : 0 < d.tree.nodes.card := card_pos.mpr ⟨0,f.occ.root⟩

theorem repeat_size (j : ℕ) (r : d.test = u.repeated j) : u.h+1 ≤ d.tree.nodes.card := by
  have h := f.occ.hits
  have sub : d.tree.tagged w d.test.tag ⊆ d.tree.nodes.erase 0 := by
    intro i hi
    obtain ⟨a,n,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨n,a⟩
  have lim : u.h ≤ (d.tree.nodes.erase 0).card := by
    have req : d.test.need = u.h := by rw [r]; rfl
    rw [req] at h
    exact h.trans (card_le_card sub)
  rw [card_erase_of_mem f.occ.root] at lim
  have := f.positive_size
  omega

omit f in
theorem repeat_penalty (j : ℕ) (r : d.test = u.repeated j) : penalty d = 1 := by
  simp [penalty,Aux.Marking.rootThreshold,r,repeated]

include b

theorem terminal_penalty (r : d.test = u.terminal) (hp : 0 ≤ u.p) :
    penalty d ≤ (1-u.p)^(u.s.m-u.f) := by
  have low : u.p ≤ 1 := b.num.low.trans (by norm_num)
  have eq := (f.occ.group_card f.occ.root).trans ((u.counts b.num).uniform _ (f.blocks 0 f.occ.root))
  have a := f.occ.arity 0 f.occ.root
  rw [f.arity] at a
  have th : d.rootThreshold = u.p := by simp [Aux.Marking.rootThreshold,r,terminal]
  rw [penalty,th]
  exact pow_le_pow_of_le_one (sub_nonneg.mpr low) (sub_le_self _ hp) (by omega)

include c

theorem shape_fee :
    3 * d.shapeCost u.s u.labels =
      (3/2) * (penalty d * (u.radius p)^d.tree.nodes.card) * u.treeFee p d := by
  let z := d.tree.nodes.card
  have mp : 0 < (u.s.m:ℝ) :=
    Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le (u.counts b.num).large)
  have eq : (u.s.m:ℝ) * (1/(u.s.m:ℝ))^z = (1/(u.s.m:ℝ))^(z-1) := by
    have a : (1/(u.s.m:ℝ))^z = 1/(u.s.m:ℝ) * (1/(u.s.m:ℝ))^(z-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ z from f.positive_size)]
    rw [a,← mul_assoc,mul_one_div_cancel mp.ne',one_mul]
  have e : exp (2/(u.s.m:ℝ))^z = exp (2*(z:ℝ)/(u.s.m:ℝ)) := by
    rw [← exp_nat_mul]
    exact congrArg exp (by ring)
  have g : (u.s.m:ℝ)*((u.radius p)^z*(u.factor p)^z) =
      Aux.price u.s.m ^ z * ((1/(u.s.m:ℝ))^(z-1)*exp (2*(z:ℝ)/u.s.m)) := by
    rw [← mul_pow,scale_factor b c,mul_pow,mul_pow,e,← eq]
    ring
  rw [f.fee_expand p]
  unfold Aux.Marking.shapeCost penalty
  dsimp only [z] at g ⊢
  linear_combination
    -(3/2) * (1-d.rootThreshold)^(d.tree.group 0).card *
      (∏ i ∈ d.tree.nodes.erase 0, d.attachmentCost u.s u.labels i) * g

end Frame
end
end Round2.Params
