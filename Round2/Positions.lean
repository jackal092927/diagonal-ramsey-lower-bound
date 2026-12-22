module

public import Round2.Counting

@[expose] public section

namespace Round2
open Finset Real MeasureTheory
noncomputable section

theorem position {m a r : ℕ} (ha : 2*a < m) (hr : r+a = m) :
    1 / (r:ℝ) ≤ 1/(m:ℝ) * exp (2*a / (m:ℝ)) := by
  have mh : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have rh : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : (m:ℝ) = r + (a:ℝ) := by exact_mod_cast hr.symm
  have h2 : (a:ℝ) ≤ r := Nat.cast_le.mpr (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  field_simp
  nlinarith

namespace Tree.Occurs
variable {E : Type} [DecidableEq E] {t : Tree E} {P : Test E} {w : Data E}
    {U W : Finset E} {m : ℕ}

theorem positions (o : t.Occurs P w U W) (unif : ∀ i ∈ t.nodes, (t.block i).card = m)
    (h : 2*P.arity ≤ m) :
    (∏ i ∈ t.nodes.erase 0, 1 / ((t.group i).card : ℝ)) ≤
      (1 / (m:ℝ))^(t.nodes.card-1) * exp (2 * t.nodes.card / (m:ℝ)) := by
  have a := o.arity_total
  have b : ∑ i ∈ t.nodes.erase 0, ((t.children i).card : ℝ) ≤ (t.nodes.card : ℝ) := by
    exact_mod_cast (sum_le_sum_of_subset (f := fun i => (t.children i).card)
      (erase_subset 0 t.nodes)).trans (show (∑ i ∈ t.nodes, (t.children i).card) ≤ t.nodes.card
        by omega)
  have h1 (i) (hi : i ∈ t.nodes.erase 0) :
      1 / ((t.group i).card : ℝ) ≤ 1/(m:ℝ) * exp (2 * (t.children i).card / (m:ℝ)) := by
    have hi' := (mem_erase.mp hi).2
    have := o.arity i hi'
    exact position (by omega) ((o.group_card hi').trans (unif i hi'))
  refine (prod_le_prod₀ (fun _ _ => by positivity) h1).trans ?_
  rw [prod_mul_distrib,prod_const,card_erase_of_mem o.root,← exp_sum,
    ← Finset.sum_div,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) (by positivity)))
    (by positivity)

theorem color_product (o : t.Occurs P w U W) (unif : ∀ i ∈ t.nodes, (t.block i).card = m)
    (hm : 1 ≤ m) : (∏ i ∈ t.nodes, (1/2:ℝ)^(t.group i).card) =
      (1/2:ℝ) * Aux.price m ^ t.nodes.card := by
  have hs : Set.PairwiseDisjoint ↑t.nodes t.group := fun _ a _ b => o.separate a b
  rw [prod_pow_eq_pow_sum, ← card_biUnion hs,o.partition,o.support_card unif hm,
    pow_succ',Aux.price,← pow_mul,mul_comm t.nodes.card]

end Tree.Occurs

namespace Aux.Marking
variable {E : Type} [DecidableEq E] {d : Marking E} {w : Data E}
  {U W : Finset E} {s : Scale}

def attachmentCost (d : Marking E) (s : Scale) (n i : ℕ) :=
  (tagLaw n).real (d.tagSet i) * exp (d.bonus s i) *
    averaged (d.rate s i) (↑(s.m-1:ℕ) / ((d.tree.group i).card : ℝ))

def shapeCost (d : Marking E) (s : Scale) (n : ℕ) :=
  let z := d.tree.nodes.card
  (1-d.rootThreshold)^(d.tree.group 0).card *
    (∏ i ∈ d.tree.nodes.erase 0, d.attachmentCost s n i) *
    ((1/2:ℝ) * price s.m ^ z) * ((1/(s.m:ℝ))^(z-1) * exp (2*z / (s.m:ℝ)))

theorem normalize_tree (o : d.tree.Occurs d.test w U W)
    (unif : ∀ i ∈ d.tree.nodes, (d.tree.block i).card = s.m) (hm : 1 ≤ s.m)
    (ha : 2*d.test.arity ≤ s.m) (hp : d.test.p ≤ 1) (n : ℕ) :
    (∏ i ∈ d.tree.nodes, d.nodeCost s n i) ≤ d.shapeCost s n := by
  have link (i) (hi : i ∈ d.tree.nodes.erase 0) : d.nodeCost s n i =
      d.attachmentCost s n i * (1/2:ℝ)^(d.tree.group i).card *
        (1 / ((d.tree.group i).card : ℝ)) := by
    rw [nodeCost,if_neg (mem_erase.mp hi).1]
    unfold linkCost attachmentCost
    dsimp only
    ring
  have pos (i) : 0 ≤ d.attachmentCost s n i := by
    unfold attachmentCost averaged
    exact mul_nonneg (mul_nonneg measureReal_nonneg (exp_pos _).le)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le)
  have ht : 0 ≤ 1-d.rootThreshold := by unfold rootThreshold; split <;> linarith
  have hc := o.color_product unif hm
  rw [← mul_prod_erase _ _ o.root] at hc
  rw [← mul_prod_erase _ _ o.root,prod_congr rfl link,prod_mul_distrib,prod_mul_distrib,
    nodeCost,if_pos rfl,rootCost,show (1-d.rootThreshold)/2 = (1-d.rootThreshold)*(1/2) by ring,
    mul_pow,shapeCost]
  rw [← hc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (o.positions unif ha)
    (mul_nonneg (mul_nonneg (pow_nonneg ht _) (prod_nonneg (fun _ _ => pos _)))
      (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity))))
  ring

end Aux.Marking
end
end Round2
