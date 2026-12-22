module

public import Round2.Marginal

@[expose] public section

open Finset MeasureTheory Real
namespace Round2
noncomputable section
open scoped Classical

def linkWeight (a u : ℝ) (m : ℕ) (t : ℝ) := exp (a - u * (max 0 (1-t))^(m-1))

theorem weighted_minimum (a u : ℝ) {r m : ℕ} (hr : 0 < r) :
    (∫ t, linkWeight a u m t * ((1-t)/2)^(r-1) ∂weightLaw) =
      exp a * (1/2:ℝ)^(r-1) * (averaged u (↑(m-1:ℕ)/r) / r) := by
  rw [weightLaw,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← minimum_integral u hr, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  dsimp only
  rw [linkWeight,max_eq_right (sub_nonneg.mpr ht.2),sub_eq_add_neg a,← neg_mul,exp_add,
    show (1-t)/2 = (1/2)*(1-t) by ring,mul_pow]
  ring

variable {E V : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]

namespace Aux.Marking
variable {K : Geometry E V} {B : Finset (Aux E)} {w : Data E}
  {d : Marking E} {U W : Finset E} {i : ℕ} {s : Scale}

def tagSet (d : Marking E) (i : ℕ) : Set ℕ :=
  if i ∈ d.tagged then {d.test.tag} else ({d.test.tag} : Set ℕ)ᶜ

omit [Fintype E] [DecidableEq E] in
theorem tag_price (hj : d.test.tag ∈ Ico 1 (n+1)) :
    (tagLaw n).real (d.tagSet i) =
      if i ∈ d.tagged then 1 / (n:ℝ) else 1 - 1 / (n:ℝ) := by
  unfold tagSet
  split
  · exact tag_singleton _ hj
  · rw [measureReal_compl (measurableSet_singleton _),probReal_univ,tag_singleton _ hj]

def bonus (d : Marking E) (s : Scale) (i : ℕ) :=
  if d.tree.link i ∈ d.Q then s.alpha*s.tau else 0

def rate (d : Marking E) (s : Scale) (i : ℕ) :=
  if d.tree.link i ∈ d.Q then s.alpha * (d.count (d.tree.link i) : ℝ) * price s.m else 0

omit [Fintype E] in
theorem only_link (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (hi : i ∈ d.tree.nodes) {v : E} (hv : v ∈ d.tree.group i ∩ d.Q) :
    i ≠ 0 ∧ d.tree.link i = v := by
  obtain ⟨a,b⟩ := mem_inter.mp hv
  obtain ⟨r,hr,hn,rfl,_⟩ := lg.eligible _ b
  have eq : i = r := by
    by_contra ne
    exact disjoint_left.mp (o.separate hi hr ne) a (o.entry _ hr hn).1
  exact eq.symm ▸ (show r ≠ 0 ∧ d.tree.link r = d.tree.link r from ⟨hn,rfl⟩)

omit [Fintype E] in
theorem rebate_link (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) (s : Scale) (z : Data E) :
    rebate s (d.tree.group i ∩ d.Q) (d.amount s z) =
      linkWeight (d.bonus s i) (d.rate s i) s.m (z.weight (d.tree.link i)) := by
  by_cases hq : d.tree.link i ∈ d.Q
  · have he : d.tree.group i ∩ d.Q = {d.tree.link i} := by
      ext v
      exact ⟨fun h => mem_singleton.mpr (only_link lg o hi h).2.symm,
        fun h => (mem_singleton.mp h).symm ▸ mem_inter.mpr ⟨(o.entry _ hi hn).1,hq⟩⟩
    rw [he,rebate,prod_singleton,linkWeight,bonus,rate,if_pos hq,if_pos hq,amount,price,
      show max 0 ((1-z.weight (d.tree.link i))/2) =
        (1/2)*max 0 (1-z.weight (d.tree.link i)) by
          rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), mul_zero]
          congr 1;ring, mul_pow]
    congr 1
    ring
  · have he : d.tree.group i ∩ d.Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v h
      exact hq ((only_link lg o hi h).2.symm ▸ (mem_inter.mp h).2)
    simp [he,rebate,linkWeight,bonus,rate,hq]

omit [Fintype E] in
theorem gate_bound (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) (s : Scale) (z : Data E) :
    d.factor s i z ≤ gate (d.tree.color i) (d.tagSet i)
      (linkWeight (d.bonus s i) (d.rate s i) s.m) (z.coords (d.tree.link i)) *
      (offer z (d.tree.link i) (d.tree.group i)).event.indicator (1 : Data E → ℝ) z := by
  by_cases h : z ∈ d.accepts i
  · have hc := h.1 _ (o.entry _ hi hn).1
    have ht : z.tag (d.tree.link i) ∈ d.tagSet i := by
      unfold tagSet
      split
      · exact (h.2.1 hn).2.2.mpr ‹_›
      · exact fun he => ‹i ∉ d.tagged› ((h.2.1 hn).2.2.mp he)
    have he : z ∈ (offer z (d.tree.link i) (d.tree.group i)).event := by
      intro e he
      obtain ⟨ne,ha⟩ := mem_erase.mp he
      exact ⟨(h.1 e ha).trans hc.symm,(h.2.1 hn).2.1 _ ha ne⟩
    rw [factor,Set.indicator_of_mem h,rebate_link lg o hi hn,Set.indicator_of_mem he]
    simp [gate,Data.coords,hc,ht]
  · rw [factor,Set.indicator_of_notMem h]
    exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

def linkCost (d : Marking E) (s : Scale) (n i : ℕ) : ℝ :=
  let r := (d.tree.group i).card
  (1/2:ℝ)^r * (tagLaw n).real (d.tagSet i) * exp (d.bonus s i) *
    (averaged (d.rate s i) (↑(s.m-1:ℕ)/r) / r)

theorem link_price (lg : d.Legal K U W B) (o : d.tree.Occurs d.test w U W)
    (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) (ha : 0 ≤ s.alpha) :
    (∫ z, d.factor s i z ∂draw E n) ≤ d.linkCost s n i := by
  have hp : 0 ≤ d.rate s i := by unfold rate price; split <;> positivity
  have hm := measurable_factor s (d := d) (i := i) (fun h => (o.entry i hi h).1)
  have hfi : Integrable (d.factor s i) (draw E n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable
      (∏ _ ∈ d.tree.group i ∩ d.Q, exp (s.alpha*s.tau))
    filter_upwards with z
    rw [Real.norm_of_nonneg (factor_nonneg s d i z)]
    exact factor_le s d ha i z
  have h := minimum_slice (o.entry _ hi hn).1 (d.tree.color i) (d.tagSet i)
    (linkWeight (d.bonus s i) (d.rate s i) s.m) (by unfold linkWeight;fun_prop)
    (fun _ => (exp_pos _).le) (M := exp (d.bonus s i))
    (fun _ _ => exp_le_exp.mpr (sub_le_self _ (mul_nonneg hp (pow_nonneg (le_max_left _ _) _))))
    _ hm hfi (gate_bound lg o hi hn s)
  have hr := card_pos.mpr (show (d.tree.group i).Nonempty from ⟨_,(o.entry _ hi hn).1⟩)
  rw [weighted_minimum _ _ hr] at h
  refine h.trans (le_of_eq ?_)
  unfold linkCost
  dsimp only
  have eq : (1/2:ℝ)^((d.tree.group i).card) = (1/2:ℝ)^((d.tree.group i).card-1) * (1/2) := by
    rw [← pow_succ,Nat.sub_add_cancel hr]
  rw [eq]
  ring

end Aux.Marking
end
end Round2
