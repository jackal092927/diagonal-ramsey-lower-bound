module

public import Round2.Density

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory
namespace Round2.Aux.Marking
open scoped Classical
noncomputable section

variable {E : Type} [DecidableEq E] (d : Marking E) (s : Scale)

/-- All constraints needed at a single group, including its link tag. -/
def accepts (i : ℕ) : Set (Data E) :=
  {w | (∀ e ∈ d.tree.group i, w.color e = d.tree.color i) ∧
    (i ≠ 0 → w.weight (d.tree.link i) ≤ d.test.p ∧
      (∀ e ∈ d.tree.group i, e ≠ d.tree.link i → w.weight (d.tree.link i) < w.weight e) ∧
      (w.tag (d.tree.link i) = d.test.tag ↔ i ∈ d.tagged)) ∧
    (i = 0 → d.test.terminal → ∀ e ∈ d.tree.group i, d.test.p < w.weight e)}

def factor (i : ℕ) : Data E → ℝ :=
  (d.accepts i).indicator fun w => rebate s (d.tree.group i ∩ d.Q) (d.amount s w)

variable {d} {U W : Finset E} {w z : Data E} {i : ℕ}

theorem accepts_same (link : i ≠ 0 → d.tree.link i ∈ d.tree.group i)
    (h : d.test.rule.Same (d.tree.group i) w z) (hw : w ∈ d.accepts i) : z ∈ d.accepts i := by
  refine ⟨fun e he => (h.col e he).symm.trans (hw.1 _ he),?_,?_⟩
  · intro hn
    obtain ⟨a,b,c⟩ := hw.2.1 hn
    have hl := link hn
    refine ⟨le_of_not_gt (fun h' => a.not_gt ((h.high _ hl).mpr h')),
      fun e he ne => (h.lt _ hl _ he).mp (b _ he ne),?_⟩
    rw [← h.tag _ hl]
    exact c
  · exact fun h0 ht e he => (h.high _ he).mp (hw.2.2 h0 ht e he)

theorem factor_local (link : i ≠ 0 → d.tree.link i ∈ d.tree.group i) :
    Depends (d.tree.group i) (d.factor s i) := by
  intro x y a
  have iff : x ∈ d.accepts i ↔ y ∈ d.accepts i :=
    ⟨accepts_same link (.of_agree a),accepts_same link (.of_agree a.symm)⟩
  by_cases h : x ∈ d.accepts i
  · rw [factor,Set.indicator_of_mem h, Set.indicator_of_mem (iff.mp h)]
    unfold rebate
    apply prod_congr rfl
    intro v hv
    rw [amount,amount,(a _ (mem_inter.mp hv).1).2.1]
  · rw [factor, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt iff.mpr h)]

theorem factor_nonneg (d : Marking E) (i : ℕ) (w : Data E) : 0 ≤ d.factor s i w := by
  unfold factor
  exact Set.indicator_nonneg (fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le) _

theorem factor_le (d : Marking E) (ha : 0 ≤ s.alpha) (i : ℕ) (w : Data E) :
    d.factor s i w ≤ ∏ _ ∈ d.tree.group i ∩ d.Q, exp (s.alpha*s.tau) := by
  by_cases h : w ∈ d.accepts i
  · rw [factor,Set.indicator_of_mem h]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun e _ =>
      exp_le_exp.mpr (sub_le_self _ (mul_nonneg ha (by unfold amount; positivity))))
  · rw [factor,Set.indicator_of_notMem h]
    exact prod_nonneg fun _ _ => (exp_pos _).le

variable [Fintype E]

theorem measurable_factor (link : i ≠ 0 → d.tree.link i ∈ d.tree.group i) :
    Measurable (d.factor s i) := by
  have ml : MeasurableSet (d.accepts i) := by
    have he : d.accepts i = d.test.rule.pattern ⁻¹' (d.test.rule.pattern '' d.accepts i) := by
      ext x
      constructor
      · exact fun h => ⟨x,h,rfl⟩
      · rintro ⟨y,hy,h⟩
        exact accepts_same link (Rule.same_of_pattern _ h) hy
    rw [he]
    exact (Set.to_countable _).measurableSet.preimage d.test.rule.pattern_meas
  exact (Finset.measurable_prod (d.tree.group i ∩ d.Q)
    (f := fun j w => exp (s.alpha*s.tau - s.alpha*d.amount s w j))
    (fun j _ => (measurable_const.sub (measurable_const.mul (d.measurable_amount s j))).exp)).indicator ml

omit [Fintype E] in
theorem factor_majorant (hq : d.Q ⊆ d.tree.support) (w : Data E) :
    ((d.localSet U W).indicator (fun x => rebate s d.Q (d.amount s x))) w ≤
      ∏ i ∈ d.tree.nodes, d.factor s i w := by
  by_cases h : w ∈ d.localSet U W
  · rw [Set.indicator_of_mem h]
    obtain ⟨⟨o,mask⟩,_⟩ := h
    have ht : ∀ i ∈ d.tree.nodes, w ∈ d.accepts i := by
      intro i hi
      refine ⟨o.mono i hi,?_,?_⟩
      · intro hn
        obtain ⟨_,h1,h2⟩ := o.entry _ hi hn
        refine ⟨h1,h2,?_⟩
        rw [←mask, Tree.tagged, mem_filter]
        exact ⟨fun a => ⟨hi,hn,a⟩,fun a => a.2.2⟩
      · rintro rfl
        exact o.stop
    have hp : Set.PairwiseDisjoint ↑d.tree.nodes (fun i => d.tree.group i ∩ d.Q) :=
      fun _ a _ b ne => (o.separate a b ne).mono inter_subset_left inter_subset_left
    have eq : d.tree.nodes.biUnion (fun i => d.tree.group i ∩ d.Q) = d.Q := by
      ext v
      constructor
      · intro a
        obtain ⟨i,_,hv⟩ := mem_biUnion.mp a
        exact (mem_inter.mp hv).2
      · intro hv
        have hs := hq hv
        rw [← o.partition] at hs
        obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hs
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hg,hv⟩⟩
    refine le_of_eq ?_
    unfold rebate
    conv_lhs => rw [← eq,prod_biUnion hp]
    exact prod_congr rfl fun i hi => (Set.indicator_of_mem (ht i hi) (fun z => rebate s (d.tree.group i ∩ d.Q) (d.amount s z))).symm
  · rw [Set.indicator_of_notMem h]
    exact prod_nonneg (fun i _ => factor_nonneg s d i w)

variable {n : ℕ} [NeZero n]

theorem integrated_factors (ha : 0 ≤ s.alpha) (o : d.tree.Occurs d.test z U W)
    (hq : d.Q ⊆ d.tree.support) {pin : Set (Data E)}
    (pin_ok : pin = Set.univ ∨ ∃ a : Aux E, pin = a.event ∧ W = a.supp ∧
      0 ≤ a.threshold ∧ a.threshold ≤ 1/3) :
    (∫ w, (d.localSet U W).indicator (fun x => rebate s d.Q (d.amount s x)) w
       ∂cond (draw E n) pin) ≤
      3 * ∏ i ∈ d.tree.nodes, ∫ w, d.factor s i w ∂draw E n := by
  let F := fun w => ∏ i ∈ d.tree.nodes, d.factor s i w
  have hm := fun i (hi : i ∈ d.tree.nodes) => measurable_factor s (d := d) (i := i)
    (fun hn => (o.entry i hi hn).1)
  have hl := fun i (hi : i ∈ d.tree.nodes) => factor_local s (d := d) (i := i)
    (fun hn => (o.entry i hi hn).1)
  have hf : Measurable F := d.tree.nodes.measurable_prod hm
  have hn (w) : 0 ≤ F w := prod_nonneg fun i _ => factor_nonneg s d i w
  have hi (μ : Measure (Data E)) [IsFiniteMeasure μ] : Integrable F μ := by
    apply Integrable.of_bound hf.aestronglyMeasurable
      (∏ i ∈ d.tree.nodes, ∏ _ ∈ d.tree.group i ∩ d.Q, exp (s.alpha*s.tau))
    filter_upwards with w
    rw [Real.norm_of_nonneg (hn w)]
    exact prod_le_prod₀ (fun i _ => factor_nonneg s d i w) (fun i _ => factor_le s d ha i w)
  have loc : Depends d.tree.support F := by
    intro x y a
    exact prod_congr rfl fun i h => hl i h (fun e he => a _
      (mem_biUnion.mpr ⟨i,h,(mem_sdiff.mp he).1⟩))
  refine (integral_mono (d.integrable U W s ha _) (hi _) (factor_majorant s hq)).trans ?_
  rw [← integral_groups d.tree.nodes d.tree.group (d.factor s)
    (fun _ a _ b => o.separate a b) hm hl]
  rcases pin_ok with rfl | ⟨a,rfl,rfl,h0,h1⟩
  · rw [cond_univ]
    exact le_mul_of_one_le_left (integral_nonneg hn) (by norm_num)
  · obtain ⟨v,hv⟩ := o.one
    exact single_hit a h0 h1 (by rw [inter_comm,hv,card_singleton]) hf loc hn (hi _)

end
end Round2.Aux.Marking
