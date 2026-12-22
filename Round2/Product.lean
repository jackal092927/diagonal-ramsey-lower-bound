module

public import Round2.Alternatives
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace Round2
noncomputable section

abbrev Datum := Bool × ℝ × ℕ
variable {E : Type}

def Data.coords (w : Data E) : E → Datum := fun e => (w.color e, w.weight e, w.tag e)
def pack (f : E → Datum) : Data E := ⟨fun e => (f e).1, fun e => (f e).2.1, fun e => (f e).2.2⟩

instance dataSpace : MeasurableSpace (Data E) := MeasurableSpace.comap Data.coords inferInstance

theorem coords_meas : Measurable (Data.coords (E := E)) := Measurable.of_comap_le le_rfl

theorem pack_meas : Measurable (pack (E := E)) := by
  apply Measurable.of_comap_le
  rw [dataSpace, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_id (α := E → Datum))

def fair : Measure Bool := uniformOn Set.univ
def weightLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
def tagLaw (n : ℕ) : Measure ℕ := uniformOn (Set.Ico 1 (n+1))
def datumLaw (n : ℕ) := fair.prod (weightLaw.prod (tagLaw n))

instance fair_prob : IsProbabilityMeasure fair :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
instance weight_prob : IsProbabilityMeasure weightLaw :=
  ⟨by simp [weightLaw, Real.volume_Ioc]⟩
instance tag_prob {n : ℕ} [NeZero n] : IsProbabilityMeasure (tagLaw n) :=
  isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) ⟨1, le_rfl, by
    have := NeZero.ne n; omega⟩
instance datum_prob {n : ℕ} [NeZero n] : IsProbabilityMeasure (datumLaw n) := by
  unfold datumLaw
  infer_instance

variable [Fintype E]
def draw (E : Type) [Fintype E] (n : ℕ) : Measure (Data E) :=
  (Measure.pi fun _ : E => datumLaw n).map pack

variable {n : ℕ} [NeZero n]
instance draw_prob : IsProbabilityMeasure (draw E n) := by
  unfold draw
  infer_instance

variable [DecidableEq E]

def paste (I : Finset E) (f : (E → Datum) × (E → Datum)) : E → Datum :=
  fun e => if e ∈ I then f.1 e else f.2 e

omit [Fintype E] in
theorem paste_meas (I : Finset E) : Measurable (paste I) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ I
  · simp only [paste, if_pos he]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [paste, if_neg he]
    exact (measurable_pi_apply e).comp measurable_snd

theorem paste_preserves (I : Finset E) (ν : Measure Datum) [IsProbabilityMeasure ν] :
    let π := Measure.pi (fun _ : E => ν)
    (π.prod π).map (paste I) = π := by
  intro π
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (paste_meas I) (MeasurableSet.univ_pi hs)]
  have he : paste I ⁻¹' (Set.univ.pi s) =
      ((I : Set E).pi s) ×ˢ (((Iᶜ : Finset E) : Set E).pi s) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      Finset.mem_coe, Finset.mem_compl, paste]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
    · rintro ⟨hx,hy⟩ i
      split
      · exact hx i ‹_›
      · exact hy i ‹_›
  rw [he, Measure.prod_prod]
  unfold π
  rw [Measure.pi_pi_finset, Measure.pi_pi_finset, Finset.prod_mul_prod_compl]

def merge (I : Finset E) (p : Data E × Data E) := splice I p.1 p.2

omit [Fintype E] in
theorem merge_meas (I : Finset E) : Measurable (merge I) := by
  apply Measurable.of_comap_le
  rw [dataSpace, MeasurableSpace.comap_comp]
  apply measurable_iff_comap_le.mp
  have he : Data.coords ∘ merge I = paste I ∘ Prod.map Data.coords Data.coords := by
    ext p e <;> by_cases he : e ∈ I <;> simp [merge, paste, splice, Data.coords, he]
  rw [he]
  exact (paste_meas I).comp (coords_meas.prodMap coords_meas)

/-- Resampling an arbitrary fixed support from an independent copy preserves
the law. This is applied separately to each proposed configuration. -/
theorem splice_preserves (I : Finset E) (n : ℕ) [NeZero n] :
    ((draw E n).prod (draw E n)).map (merge I) = draw E n := by
  have he : merge I ∘ Prod.map pack pack = pack ∘ paste I := by
    funext p
    unfold Function.comp merge splice pack
    simp only [Prod.map_fst, Prod.map_snd]
    congr 1 <;> ext e <;> by_cases he : e ∈ I <;> simp [paste, he]
  unfold draw
  rw [Measure.map_prod_map _ _ pack_meas pack_meas,
    Measure.map_map (merge_meas I) (pack_meas.prodMap pack_meas), he,
    ← Measure.map_map pack_meas (paste_meas _), paste_preserves]

omit [Fintype E] [DecidableEq E] in
theorem Agree.symm {I : Finset E} {x y : Data E} (h : Agree I x y) : Agree I y x :=
  fun e he => ⟨(h e he).1.symm, (h e he).2.1.symm, (h e he).2.2.symm⟩

theorem independent {I J : Finset E} (hd : Disjoint I J)
    {S T : Set (Data E)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (sl : Local I (fun w => w ∈ S)) (tl : Local J (fun w => w ∈ T)) :
    (draw E n).real (S ∩ T) = (draw E n).real S * (draw E n).real T := by
  have he : merge I ⁻¹' (S ∩ T) = S ×ˢ T := by
    ext p
    have h1 : Agree I (merge I p) p.1 := splice_in
    have h2 : Agree J (merge I p) p.2 := by
      intro e he
      have hi := Finset.disjoint_left.mp hd.symm he
      simp [merge, splice, hi]
    exact ⟨fun h => ⟨sl h1 h.1, tl h2 h.2⟩, fun h => ⟨sl h1.symm h.1, tl h2.symm h.2⟩⟩
  have h := map_measureReal_apply (μ := (draw E n).prod (draw E n)) (merge_meas I) (hs.inter ht)
  rw [splice_preserves, he, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at h
  exact h

end
end Round2
