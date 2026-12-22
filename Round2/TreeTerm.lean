module

public import Round2.Selection
public import Round2.Closure

@[expose] public section

open Finset Real ProbabilityTheory MeasureTheory
namespace Round2.Aux
open scoped Classical
noncomputable section

variable {E V : Type} [DecidableEq E] [Fintype E] {n : ℕ} [NeZero n]

/-- A fixed marked embedding with fixed set of tagged node names. Q is a
subset of its clean eligible side links. Each count is computed before
removing blocks that intersect a second exposed variable. -/
structure Marking (E : Type) where
  tree : Tree E
  mark : ℕ
  test : Test E
  tagged : Finset ℕ
  Q : Finset E
  count : E → ℕ

namespace Marking

variable (d : Marking E) (K : Geometry E V) (G : Finset E → Set (Data E))
  (U W : Finset E) (B : Finset (Aux E)) (s : Scale)

def success := joint (system K) G (U \ W) (retain supp (U \ W) B) ∩
  {w | d.tree.Selected d.test w U W ∧ d.tree.tagged w d.test.tag = d.tagged}

def localSet := {w | d.tree.Occurs d.test w U W ∧ d.tree.tagged w d.test.tag = d.tagged} ∩
  physical E

def amount (w : Data E) (v : E) :=
  (d.count v : ℝ) * (max 0 ((1 - w.weight v)/2))^(s.m-1)

def loss (d₂ : ℕ) := ((d.tree.support ∪ W).card : ℝ) * d₂ * price s.m

def term (n d₂ : ℕ) (pin : Set (Data E)) : Term E (Aux E) (Data E) where
  support := d.tree.support
  pivots := d.Q
  alternatives := pool K B d.tree d.mark d.test U W
  nominal := d.amount s
  localTest := fun w => w ∈ d.localSet U W
  wins := (merge (d.tree.support ∪ W) ⁻¹' d.success K G U W B) ∩ (physical E ×ˢ Set.univ)
  piece := pin ∩ d.success K G U W B
  exposedLaw := cond (draw E n) pin
  shortfall := d.loss W s d₂

omit [DecidableEq E] [Fintype E] in
theorem measurable_amount (v : E) : Measurable fun w => d.amount s w v := by
  unfold amount
  have h := weight_meas v
  fun_prop

theorem integrable (hs : 0 ≤ s.alpha) (μ : Measure (Data E)) [IsFiniteMeasure μ] :
    Integrable ((d.localSet U W).indicator (fun w => rebate s d.Q (d.amount s w))) μ := by
  have ml : MeasurableSet (d.localSet U W) :=
    (d.tree.occurs_meas d.test U W d.tagged).inter physical_meas
  have mr : Measurable (fun w => rebate s d.Q (d.amount s w)) := by
    exact d.Q.measurable_prod (f := fun i w => exp (s.alpha*s.tau - s.alpha*d.amount s w i))
      (fun i _ => (measurable_const.sub (measurable_const.mul (d.measurable_amount s i))).exp)
  apply Integrable.of_bound (mr.indicator ml).aestronglyMeasurable
    (∏ _ ∈ d.Q, exp (s.alpha*s.tau))
  filter_upwards with w
  by_cases h : w ∈ d.localSet U W
  · rw [Set.indicator_of_mem h, Real.norm_of_nonneg
      (show 0 ≤ rebate s d.Q (d.amount s w) from prod_nonneg fun _ _ => (exp_pos _).le)]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ =>
      exp_le_exp.mpr (sub_le_self _ (mul_nonneg hs (by unfold amount; positivity))))
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact prod_nonneg fun _ _ => (exp_pos _).le

structure Legal (d : Marking E) (K : Geometry E V) (U W : Finset E) (B : Finset (Aux E)) : Prop where
  inside : d.tree.support ⊆ U
  marked : d.tree.Marked d.mark W
  pivot : d.Q ⊆ U
  blocks : ∀ ⦃Y⦄, Y ∈ K.blocks → d.test.blocks Y
  threshold : d.test.p = K.p
  room : (B.image Aux.pivot).card + d.test.limit ≤ K.countCap
  space : 2*d.test.limit ≤ K.degreeCap
  eligible : ∀ v ∈ d.Q, ∃ r ∈ d.tree.nodes, r ≠ 0 ∧ d.tree.link r = v ∧
    ¬ d.tree.Below r d.mark ∧ (∀ i ∈ d.tree.nodes, d.tree.Below r i → i ∉ d.tagged) ∧
    cool K B v ∧ d.count v = (available K d.test d.tree U r).card

variable {d K G U W B s} {ω : ℝ} {d₂ : ℕ}

/-- A concrete regular summand of (7). No hypothesis on the probability of
selection or on the integral of the rebate. -/
theorem sound (law : Counts K s ω) (code : Codegree K d₂) (hs : Slack s)
    (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W) (loc : ∀ U, Local U (fun w => w ∈ G U))
    (gm : ∀ U, MeasurableSet (G U)) (old : Valid K U B) (ok : d.Legal K U W B)
    {pin : Set (Data E)} (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    {M T : ℝ} (size : (d.tree.support.card : ℝ) ≤ M)
    (cost : ((d.tree.support ∪ W).card : ℝ) * s.ell + d.Q.card * d.loss W s d₂ ≤ T) :
    Sound (d.term K G U W B s n d₂ pin) (system K) (draw E n) G s U W B
      ((draw E n).real pin) M T := by
  have hm : MeasurableSet (d.success K G U W B) :=
    (joint_meas (gm _)).inter (d.tree.select_meas _ _ _ _)
  have hl' : Local (d.tree.support ∪ W) (fun w => w ∈ pin) :=
    fun _ _ h => hl (fun e he => h e (mem_union_right _ he))
  refine ⟨ok.inside,size,cost,fun a ha hv => (old.each a ha).2.2.1 (ok.pivot hv),
    (inferInstance : IsFiniteMeasure (cond (draw E n) pin)),
    (hm.preimage (merge_meas _)).inter (physical_meas.prod MeasurableSet.univ),
    d.integrable U W s hs.positive (cond (draw E n) pin), (split_valid _ n hp hm hl').le,
    ?_, ?_, ?_⟩
  · rintro x z ⟨⟨h,sel,tags⟩,valid,_⟩
    obtain ⟨o,j⟩ := inclusion_pool her loc ok.marked h sel
    exact ⟨⟨⟨o,(Tree.tags_on_support sel.1 splice_in).symm.trans tags⟩,valid⟩,j⟩
  · rintro x ⟨⟨o,_⟩,h⟩
    exact pool_valid old o ok.threshold h ok.room ok.space
  · rintro x ⟨⟨o,mask⟩,h⟩ v hv
    obtain ⟨r,hr,hn,rfl,off,clean,hc,num⟩ := ok.eligible v hv
    have no : ∀ i ∈ d.tree.nodes, d.tree.Below r i → x.tag (d.tree.link i) ≠ d.test.tag := by
      intro i hi hb he
      have hne : i ≠ 0 := by have := hb.le o; omega
      apply clean i hi hb
      rw [← mask]
      exact mem_filter.mpr ⟨hi,hne,he⟩
    have h0 := (o.entry r hr hn).2.1.trans (ok.threshold.le.trans law.low)
    have hk : 0 ≤ (1 - x.weight (d.tree.link r)) / 2 := by linarith
    change d.amount s x (d.tree.link r) - d.loss W s d₂ ≤ _
    rw [amount, max_eq_right hk, num]
    exact concrete_mass law code ok.blocks ok.threshold o hr hn off no hc (h _)

end Marking
end
end Round2.Aux
