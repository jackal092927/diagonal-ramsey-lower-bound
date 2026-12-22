module

public import Round2.NodePrice

@[expose] public section

open Finset MeasureTheory
namespace Round2.Aux.Marking
noncomputable section
open scoped Classical

variable {E : Type} {n : ℕ} [NeZero n]
def maskPrice (n : ℕ) (S T : Finset ℕ) :=
  (∏ _ ∈ T, 1 / (n:ℝ)) * ∏ _ ∈ S \ T, (1 - 1 / (n:ℝ))

theorem mask_product (d : Marking E) (hj : d.test.tag ∈ Ico 1 (n+1)) (S : Finset ℕ) :
    (∏ i ∈ S, (tagLaw n).real (d.tagSet i)) = maskPrice n S (S ∩ d.tagged) := by
  have hs : S ∩ d.tagged ⊆ S := inter_subset_left
  rw [← prod_sdiff hs, mul_comm, maskPrice]
  refine congrArg₂ (fun a b : ℝ => a*b) ?_ ?_
  · exact prod_congr rfl fun i hi => by rw [tag_price hj,if_pos (mem_inter.mp hi).2]
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    rw [tag_price hj,if_neg (fun h => b (mem_inter.mpr ⟨a,h⟩))]

/-- Path links do not contribute to the clean-branch test. All possible
tag patterns on any fixed collection of those links have total weight one. -/
theorem mask_total (n : ℕ) (S : Finset ℕ) :
    (∑ T ∈ S.powerset, maskPrice n S T) = 1 := by
  unfold maskPrice
  rw [← Finset.prod_add (fun _ => 1/(n:ℝ)) (fun _ => 1-1/(n:ℝ)) S]
  simp

end
end Round2.Aux.Marking
