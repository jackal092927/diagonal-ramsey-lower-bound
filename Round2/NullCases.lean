module

public import Round2.Marginal
public import Round2.Clusters

@[expose] public section

namespace Round2
open Finset MeasureTheory ProbabilityTheory Filter
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} [NeZero n]

theorem legal_tag (v : E) : ∀ᵐ w ∂draw E n, w.tag v ∈ Ico 1 (n+1) := by
  have h : Measurable (fun w : Data E => w.coords v) := (measurable_pi_apply v).comp coords_meas
  have a : ∀ᵐ w ∂(draw E n).map (fun w => w.coords v), w.2.2 ∈ Ico 1 (n+1) := by
    rw [datum_marginal]
    have ok : ∀ᵐ j ∂tagLaw n, j ∈ Ico 1 (n+1) := by
      unfold tagLaw uniformOn ProbabilityTheory.cond
      apply Measure.ae_smul_measure
      simpa using (ae_restrict_mem (μ := Measure.count) (measurableSet_Ico (a := 1) (b := n+1)))
    exact Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually ok)
  exact ae_of_ae_map h.aemeasurable a

theorem weight_avoid (v : E) (t : ℝ) : ∀ᵐ w ∂draw E n, t ≠ w.weight v := by
  have h : Measurable (fun w : Data E => w.coords v) := (measurable_pi_apply v).comp coords_meas
  have a : ∀ᵐ w ∂(draw E n).map (fun w => w.coords v), t ≠ w.2.1 := by
    rw [datum_marginal]
    have ok : ∀ᵐ y ∂weightLaw, t ≠ y := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp
    exact Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ok)
  exact ae_of_ae_map h.aemeasurable a


theorem weight_different {i j : E} (ne : j ≠ i) :
    ∀ᵐ w ∂draw E n, w.weight i ≠ w.weight j := by
  have hp : MeasurableSet {w : Data E | w.weight i ≠ w.weight j} :=
    (measurableSet_eq_fun (weight_meas i) (weight_meas j)).compl
  rw [← splice_preserves ({i} : Finset E) n,ae_map_iff (merge_meas _).aemeasurable hp]
  apply (Measure.ae_prod_iff_ae_ae (hp.preimage (merge_meas _))).mpr
  filter_upwards with x
  filter_upwards [weight_avoid (n := n) j (x.weight i)] with y hy
  simpa [merge,splice,ne] using hy

/-- No regularity of the pin is needed for absolute continuity, including
the zero-law case. All local restrictions consequently have distinct weights. -/
theorem data_ae (pin : Set (Data E)) :
    ∀ᵐ w ∂cond (draw E n) pin, (∀ i, w.tag i ∈ Ico 1 (n+1)) ∧ Function.Injective w.weight := by
  unfold ProbabilityTheory.cond
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  have hw : ∀ᵐ w ∂draw E n, ∀ i j, w.weight i = w.weight j → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases eq : j = i
    · exact Eventually.of_forall fun _ _ => eq.symm
    filter_upwards [weight_different (n := n) eq] with w h
    exact fun e => (h e).elim
  filter_upwards [hw,ae_all_iff.mpr (legal_tag (E := E) (n := n))] with w h g
  exact ⟨g,fun {_ _} => h _ _⟩

namespace Params

theorem exceptional_ae {u : Params} (b : u.Numeric) (hf : u.f ≤ u.s.m)
    (pin : Set (Data u.E)) :
    ∀ᵐ w ∂cond u.law pin, ∀ S W, ¬Disjoint S W →
      w ∈ u.tests.exceptional u.allTests S W → u.tests.Obstruction u.s.m S W w := by
  letI : NeZero u.labels := ⟨b.tags⟩
  filter_upwards [data_ae (n := u.labels) pin] with w ok
  exact fun _ _ h ex => obstruction b hf ex h (fun i _ => ok.1 i) ok.2.injOn

end Params
end
end Round2
