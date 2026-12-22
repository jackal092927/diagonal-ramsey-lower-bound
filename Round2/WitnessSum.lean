module

public import Round2.Witnesses

@[expose] public section

namespace Round2
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Rule
variable {E ι : Type} [DecidableEq E] [Fintype E] {W : Finset E} {g : Rule E}
  {pin : Set (Data E)} {n : ℕ} [NeZero n]

def bySupport (g : Rule E) (L : Finset ι) (a : ι → Finset (Finset E)) (S : Finset E) :=
  ⋃ i ∈ L.filter (fun i => spanSet (a i) = S), g.allDanger (a i)

omit [Fintype E] in
theorem bySupport_mem {w : Data E} {S : Finset E} {L : Finset ι} {a : ι → Finset (Finset E)}
    (h : ∃ i ∈ L, spanSet (a i) = S ∧ w ∈ g.allDanger (a i)) : w ∈ g.bySupport L a S := by
  obtain ⟨i,hi,e,b⟩ := h
  exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,b⟩

/-- Each family is charged at most once over all possible minimal supports. -/
theorem bySupport_sum (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (h0 : 0 ≤ g.p) (h1 : g.p ≤ 1) (L : Finset ι) (a : ι → Finset (Finset E))
    (Z : Finset (Finset E)) :
    ∑ S ∈ Z, (cond (draw E n) pin).real (g.bySupport L a S) ≤
      ∑ i ∈ L, weight g.p W (a i) := by
  refine le_trans (b := ∑ S ∈ Z, ∑ i ∈ L, if spanSet (a i) = S then weight g.p W (a i) else 0)
    (sum_le_sum fun S _ => ?_) ?_
  · rw [← sum_filter]
    refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum ?_)
    exact fun i _ => family_price hp hl h0 h1 (a i)
  · rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_ite_eq]
    unfold weight
    split <;> first | exact le_rfl | positivity

end Rule

namespace Params
open Rule
variable {u : Params} {U W : Finset u.E} {B : Finset (Aux u.E)} {pin : Set (Data u.E)}

def pairSum (u : Params) (U W : Finset u.E) :=
  ∑ i ∈ pairs (u.available U) W, weight u.p W (duo i)

def clusterSum (u : Params) (U W : Finset u.E) :=
  ∑ A ∈ clusters (u.available U) W u.s.m (u.tests.H+2*u.tests.M+2), weight u.p W A

def exceptionSum (u : Params) (U W : Finset u.E) (pin : Set (Data u.E)) :=
  ∑ S ∈ Aux.supports u.tests u.s U W,
    (cond u.law pin).real (u.tests.exceptional u.allTests S W)

theorem exceptional_bound (b : u.Numeric) (room : u.Space)
    (scenario : u.Scenario U W B pin) (h0 : 0 ≤ u.p) (hf : u.f ≤ u.s.m) :
    u.exceptionSum U W pin ≤ u.manySum U W pin + u.pairSum U W + u.clusterSum U W := by
  letI : NeZero u.labels := ⟨b.tags⟩
  obtain ⟨_,_,hp,hl⟩ := u.prepare room scenario
  have h1 : u.p ≤ 1 := b.low.trans (by norm_num)
  let Z := Aux.supports u.tests u.s U W
  let ν := cond u.law pin
  let L := pairs (u.available U) W
  let M := clusters (u.available U) W u.s.m (u.tests.H+2*u.tests.M+2)
  let P := u.tests.bySupport L duo
  let Q := u.tests.bySupport M id
  have a : ∑ S ∈ Z, ν.real (P S) ≤ u.pairSum U W :=
    bySupport_sum (g := u.tests) (n := u.labels) hp hl h0 h1 L duo Z
  have d : ∑ S ∈ Z, ν.real (Q S) ≤ u.clusterSum U W :=
    bySupport_sum (g := u.tests) (n := u.labels) hp hl h0 h1 M id Z
  refine le_trans ?_ (add_le_add (add_le_add (le_refl (u.manySum U W pin)) a) d)
  unfold manySum
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  obtain ⟨sub,_,touch⟩ := mem_filter.mp hs
  have haveBlock : ∀ F ∈ u.tests.blocks, F ⊆ S → F ∈ u.available U :=
    fun _ h t => mem_filter.mpr ⟨h,Subset.trans t (mem_powerset.mp sub)⟩
  let C : Set (Data u.E) := {w | u.tests.Many S w}
  have cover : ∀ᵐ w ∂ν, w ∈ u.tests.exceptional u.allTests S W → w ∈ (C ∪ P S) ∪ Q S := by
    filter_upwards [exceptional_ae b hf pin] with w good
    intro ex
    rcases good S W touch ex with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (bySupport_mem (pair_cover touch h haveBlock)))
    · exact Or.inr (bySupport_mem (a := id) (cluster_cover touch h haveBlock))
  have m : ν.real (u.tests.exceptional u.allTests S W) ≤ ν.real ((C ∪ P S) ∪ Q S) :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae cover)
  exact m.trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

end Params
end
end Round2
