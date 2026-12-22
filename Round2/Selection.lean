module

public import Round2.Patterns
public import Round2.Probability

@[expose] public section

namespace Round2
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type} [DecidableEq E] {P : Test E} {U W : Finset E}
  {y z : Data E} {t : Tree E}

def Test.rule (P : Test E) : Rule E := ⟨∅,P.p,0,0,0⟩

variable [Fintype E]

omit [DecidableEq E] in
theorem Tree.same_tags (t : Tree E) (h : P.rule.Same univ y z) :
    t.tagged y P.tag = t.tagged z P.tag :=
  filter_congr fun i _ => by rw [h.tag (t.link i) (mem_univ _)]

theorem Tree.Occurs.same (o : t.Occurs P y U W) (h : P.rule.Same univ y z) :
    t.Occurs P z U W := by
  refine ⟨o.root,o.size,o.valid,o.arity,o.parent,o.links,o.distinct,o.meet,?_,?_,?_,?_,o.one⟩
  · exact fun i hi e he => (h.col _ (mem_univ e)).symm.trans (o.mono _ hi _ he)
  · intro i hi hn
    obtain ⟨a,b,c⟩ := o.entry i hi hn
    refine ⟨a,le_of_not_gt (fun r => b.not_gt ((h.high _ (mem_univ _)).mpr r)),?_⟩
    exact fun e he ne => (h.lt _ (mem_univ _) _ (mem_univ _)).mp (c e he ne)
  · exact fun a e he => (h.high _ (mem_univ _)).mp (o.stop a e he)
  · rw [← t.same_tags h]
    exact o.hits

/-- This includes the competing-tree quantifier. No countability of raw
trees or of arbitrary unused fields in a tree representation is needed. -/
theorem Tree.select_meas (t : Tree E) (P : Test E) (U W : Finset E) (L : Finset ℕ) :
    MeasurableSet {w | t.Selected P w U W ∧ t.tagged w P.tag = L} := by
  let S := {w | t.Selected P w U W ∧ t.tagged w P.tag = L}
  have he : S = P.rule.pattern ⁻¹' (P.rule.pattern '' S) := by
    ext w
    constructor
    · exact fun hw => ⟨w,hw,rfl⟩
    · rintro ⟨v,⟨⟨o,s⟩,l⟩,h⟩
      have a := Rule.same_of_pattern univ h
      have b := Rule.same_of_pattern univ h.symm
      exact ⟨⟨o.same a, fun r hr => s r (hr.same b)⟩,(t.same_tags b).trans l⟩
  change MeasurableSet S
  rw [he]
  exact (Set.to_countable _).measurableSet.preimage P.rule.pattern_meas

theorem Tree.occurs_meas (t : Tree E) (P : Test E) (U W : Finset E) (L : Finset ℕ) :
    MeasurableSet {w | t.Occurs P w U W ∧ t.tagged w P.tag = L} := by
  let S := {w | t.Occurs P w U W ∧ t.tagged w P.tag = L}
  have he : S = P.rule.pattern ⁻¹' (P.rule.pattern '' S) := by
    ext w
    constructor
    · exact fun hw => ⟨w,hw,rfl⟩
    · rintro ⟨v,⟨o,l⟩,h⟩
      have a := Rule.same_of_pattern univ h
      exact ⟨o.same a,(t.same_tags a).symm.trans l⟩
  change MeasurableSet S
  rw [he]
  exact (Set.to_countable _).measurableSet.preimage P.rule.pattern_meas

omit [Fintype E] in
theorem Tree.tags_on_support (o : t.Occurs P y U W) (h : Agree (t.support ∪ W) y z) :
    t.tagged y P.tag = t.tagged z P.tag := by
  apply filter_congr
  intro i hi
  by_cases hn : i = 0
  · simp [hn]
  · have e := (mem_sdiff.mp (o.entry i hi hn).1).1
    rw [(h _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,e⟩))).2.2]

omit [DecidableEq E] [Fintype E] in
theorem weight_meas (e : E) : Measurable (fun w : Data E => w.weight e) :=
  ((measurable_pi_apply e).comp coords_meas).snd.fst

def physical (E : Type) : Set (Data E) := {w | ∀ e, 0 ≤ w.weight e}

omit [DecidableEq E] in
theorem physical_meas : MeasurableSet (physical E) := by
  rw [physical, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (weight_meas i)

omit [DecidableEq E] in
theorem physical_ae (n : ℕ) [NeZero n] : ∀ᵐ w ∂draw E n, w ∈ physical E := by
  rw [draw]
  apply (ae_map_iff pack_meas.aemeasurable (p := fun w => w ∈ physical E) physical_meas).mpr
  have h : ∀ᵐ x ∂weightLaw, 0 ≤ x := (ae_restrict_mem measurableSet_Ioc).mono (fun _ u => u.1.le)
  have h' : ∀ᵐ d ∂datumLaw n, 0 ≤ d.2.1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h)
  apply ae_all_iff.mpr
  intro i
  exact Measure.pi_eval_preimage_null (fun _ : E => datumLaw n) (i := i)
    (s := {d | ¬ 0 ≤ d.2.1}) h'

/-- Discarding a null set only on the exposed copy keeps the split exact.
The pin is either an additional event or the whole space. -/
theorem split_valid (I : Finset E) (n : ℕ) [NeZero n] {pin S : Set (Data E)}
    (hp : MeasurableSet pin) (hs : MeasurableSet S)
    (hl : Local I (fun w => w ∈ pin)) :
    (draw E n).real (pin ∩ S) = (draw E n).real pin *
      ((cond (draw E n) pin).prod (draw E n)).real
      ((merge I ⁻¹' S) ∩ (physical E ×ˢ Set.univ)) := by
  rw [split_pinned I hp hs hl]
  have a : ∀ᵐ w ∂cond (draw E n) pin, w ∈ physical E :=
    (cond_absolutelyContinuous.ae_le (physical_ae n))
  have b : ∀ᵐ w ∂(cond (draw E n) pin).prod (draw E n), w.1 ∈ physical E :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually a
  congr 1
  apply measureReal_congr
  filter_upwards [b] with w hw
  exact propext ⟨fun h => ⟨h,hw,Set.mem_univ _⟩, fun h => h.1⟩

end
end Round2
