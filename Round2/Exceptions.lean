module

public import Round2.Support
public import Round2.TreeTerm

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
namespace Round2
open scoped Classical
noncomputable section
variable {E V : Type} [DecidableEq E] [Fintype E]
  {S U W : Finset E} {G : Finset E → Set (Data E)}
  {K : Geometry E V} {B : Finset (Aux E)} {s : Scale}

namespace Rule
def matchesAny (J : Finset (Test E)) (S W : Finset E) :=
  {w | ∃ P ∈ J, ∃ t : Tree E, t.Occurs P w S W}

def exceptional (g : Rule E) (J : Finset (Test E)) (S W : Finset E) :=
  g.minimal S \ matchesAny J S W

theorem matches_meas (J : Finset (Test E)) (S W : Finset E) :
    MeasurableSet (matchesAny J S W) := by
  let A := fun P : Test E => {w | ∃ t : Tree E, t.Occurs P w S W}
  have h : matchesAny J S W = ⋃ P : J, A P.val := by
    ext w
    simp [matchesAny,A]
  rw [h]
  apply MeasurableSet.iUnion
  intro P
  have he : A P.val = P.val.rule.pattern ⁻¹' (P.val.rule.pattern '' A P.val) := by
    ext w
    constructor
    · exact fun hw => ⟨w,hw,rfl⟩
    · rintro ⟨v,⟨t,o⟩,hv⟩
      exact ⟨t,o.same (same_of_pattern univ hv)⟩
  rw [he]
  exact (Set.to_countable _).measurableSet.preimage P.val.rule.pattern_meas

theorem exceptional_meas (g : Rule E) (J : Finset (Test E)) (S W : Finset E) :
    MeasurableSet (g.exceptional J S W) := by
  have he : g.minimal S = (g.intrinsic S)ᶜ ∩ ⋂ T : {T // T ⊂ S}, g.intrinsic T.val := by
    ext w
    simp [minimal]
  rw [exceptional,he]
  exact ((g.measurable_intrinsic _).compl.inter
    (MeasurableSet.iInter (fun _ => g.measurable_intrinsic _))).diff (matches_meas J S W)

omit [Fintype E] in
theorem exceptional_local (g : Rule E) (J : Finset (Test E)) (S W : Finset E) :
    Local (S ∪ W) (fun w => w ∈ g.exceptional J S W) := by
  rintro y z a ⟨⟨bad,min⟩,no⟩
  refine ⟨⟨fun h => bad (g.local_intrinsic S (fun _ he => a.symm _ (mem_union_left _ he)) h),
    fun T ht => g.local_intrinsic T (fun _ he => a _ (mem_union_left _ (ht.1 he))) (min T ht)⟩,?_⟩
  rintro ⟨P,hP,t,o⟩
  apply no
  refine ⟨P,hP,t,o.localize ?_⟩
  intro v hv
  apply a.symm
  rcases mem_union.mp hv with h | h
  · obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
    exact mem_union_left _ ((o.valid i hi).2 hv)
  · exact mem_union_right _ h

end Rule

namespace Aux

def exceptionalTerm (K : Geometry E V) (G : Finset E → Set (Data E))
    (U W : Finset E) (B : Finset (Aux E)) (n : ℕ) (pin : Set (Data E))
    (S : Finset E) (A : Set (Data E)) : Term E (Aux E) (Data E) where
  support := S
  pivots := ∅
  alternatives := fun _ => ∅
  nominal := fun _ _ => 0
  localTest := fun w => w ∈ A
  wins := merge (S ∪ W) ⁻¹' (joint (system K) G (U \ W) (retain supp (U \ W) B) ∩ A)
  piece := pin ∩ (joint (system K) G (U \ W) (retain supp (U \ W) B) ∩ A)
  exposedLaw := cond (draw E n) pin
  shortfall := 0

variable {n : ℕ} [NeZero n] {pin A : Set (Data E)}

omit [NeZero n] in
theorem exceptional_price (ha : MeasurableSet A) :
    (exceptionalTerm K G U W B n pin S A).localIntegral s =
      (cond (draw E n) pin).real A := by
  simp [Term.localIntegral,Term.localWeight,exceptionalTerm,rebate]
  exact integral_indicator_one ha

theorem exceptional_sound (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W)
    (loc : ∀ U, Local U (fun w => w ∈ G U)) (gm : ∀ U, MeasurableSet (G U))
    (old : Valid K U B) (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin))
    (ha : MeasurableSet A) (la : Local (S ∪ W) (fun w => w ∈ A)) (inside : S ⊆ U)
    {M T : ℝ} (size : (S.card : ℝ) ≤ M) (cost : ((S ∪ W).card : ℝ)*s.ell ≤ T) :
    Sound (exceptionalTerm K G U W B n pin S A) (system K) (draw E n) G s U W B
      ((draw E n).real pin) M T := by
  have hm := (joint_meas (K := K) (B := retain supp (U \ W) B) (gm (U \ W))).inter ha
  have hl' : Local (S ∪ W) (fun w => w ∈ pin) :=
    fun _ _ h => hl (fun e he => h e (mem_union_right _ he))
  refine ⟨inside,size,by simpa [exceptionalTerm] using cost,by simp [exceptionalTerm],
    (inferInstance : IsFiniteMeasure (cond (draw E n) pin)),hm.preimage (merge_meas _),?_,
    (split_pinned _ hp hm hl').le,?_,?_,by simp [exceptionalTerm]⟩
  · simpa [Term.localWeight,exceptionalTerm,rebate] using
      ((integrable_const (μ := cond (draw E n) pin) (1:ℝ)).indicator ha)
  · rintro x z ⟨h,hm⟩
    have sub : U \ (S ∪ W) ⊆ U \ W := sdiff_subset_sdiff (Subset.refl U) subset_union_right
    refine ⟨la splice_in hm,?_⟩
    simp only [exceptionalTerm,union_empty]
    exact joint_local loc _ B splice_out (joint_restrict her B sub h)
  · intro x _
    simp only [exceptionalTerm,union_empty]
    exact old.restrict sdiff_subset

end Aux
end
end Round2
