module

public import Round2.Intrinsic
public import Round2.Product

@[expose] public section

namespace Round2.Rule
open MeasureTheory Finset
noncomputable section
variable {E : Type} [Fintype E]

def pattern (K : Rule E) (w : Data E) : E → Bool × ℕ × Prop × (E → Prop) :=
  fun e => (w.color e, w.tag e, K.p < w.weight e, fun a => w.weight e < w.weight a)

omit [Fintype E] in
theorem pattern_meas (K : Rule E) : Measurable K.pattern := by
  have m (e : E) : Measurable (fun w : Data E => w.coords e) :=
    (measurable_pi_apply e).comp coords_meas
  refine measurable_pi_iff.mpr fun e => (m e).fst.prodMk ((m e).snd.snd.prodMk
    (Measurable.prodMk ?_ (measurable_pi_iff.mpr fun a => ?_)))
  · exact measurableSet_setOf.mp (measurableSet_lt measurable_const (m e).snd.fst)
  · exact measurableSet_setOf.mp (measurableSet_lt (m e).snd.fst (m a).snd.fst)

omit [Fintype E] in
theorem same_of_pattern {K : Rule E} {w y : Data E} (U : Finset E)
    (h : K.pattern w = K.pattern y) : K.Same U w y := by
  have a (e : E) := Prod.mk.inj (show (w.color e, w.tag e, K.p < w.weight e,
    fun a => w.weight e < w.weight a) = (y.color e, y.tag e, K.p < y.weight e,
    fun a => y.weight e < y.weight a) from congrFun h e)
  have b (e : E) := Prod.mk.inj (a e).2
  have c (e : E) := Prod.mk.inj (b e).2
  exact ⟨fun e _ => (a e).1, fun e _ => (b e).1, fun e _ => Iff.of_eq (c e).1,
    fun e _ f _ => Iff.of_eq (congrFun (c e).2 f)⟩

theorem measurable_intrinsic (K : Rule E) (U : Finset E) : MeasurableSet (K.intrinsic U) := by
  have h : K.intrinsic U = K.pattern ⁻¹' (K.pattern '' K.intrinsic U) := by
    ext w
    constructor
    · exact fun hw => ⟨w, hw, rfl⟩
    · rintro ⟨y,hy,he⟩
      exact descend hy (Subset.refl _) (same_of_pattern U he.symm)
  rw [h]
  exact (Set.to_countable _).measurableSet.preimage K.pattern_meas

end
end Round2.Rule
