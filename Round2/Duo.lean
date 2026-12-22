module

public import Round2.StepSum

@[expose] public section

namespace Round2.Rule
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [DecidableEq E] {W F G : Finset E} {L : Finset (Finset E)}
  {m : ℕ} {p : ℝ}

def hitWeight (m : ℕ) (Z Y : Finset E) := (2:ℝ)^(Y ∩ Z).card * Aux.price m

theorem hit_nn (m : ℕ) (Z Y : Finset E) : 0 ≤ hitWeight m Z Y := by
  unfold hitWeight Aux.price
  positivity

theorem duo_price (hp : 0 ≤ p) (hm : 1 ≤ m) (hf : F.card = m) (hg : G.card = m)
    (ne : F ≠ G) (W : Finset E) :
    weight p W (duo (F,G)) ≤ ((1+p)^m)^2 * (hitWeight m W F * hitWeight m (W ∪ F) G) := by
  have h := off_insert W G {F}
  simp only [spanSet,singleton_biUnion,id_eq,biUnion_insert] at h
  have c : (duo (F,G)).card = 2 := by simp [duo,ne]
  have a := block_price hp hm hf W
  have b := block_price hp hm hg (W ∪ F)
  rw [weight,c,span_duo,show F ∪ G = G ∪ F from union_comm _ _,h,pow_add]
  refine le_trans ?_ ((mul_le_mul a b (by positivity) (by unfold Aux.price; positivity)).trans ?_)
  · exact le_of_eq (by ring)
  · unfold hitWeight
    exact le_of_eq (by ring)

def front (L : Finset (Finset E)) (W : Finset E) := L.filter fun F => ¬Disjoint F W

def after (L : Finset (Finset E)) (W F : Finset E) :=
  L.filter fun G => G ≠ F ∧ 2 ≤ (G ∩ F).card ∧ (G ∩ W).card ≤ (F ∩ W).card

theorem pair_order (hp : 0 ≤ p) (hm : 1 ≤ m) (unif : ∀ Y ∈ L, Y.card = m) (W : Finset E) :
    ∑ i ∈ pairs L W, weight p W (duo i) ≤
      ((1+p)^m)^2 * ∑ F ∈ front L W, hitWeight m W F *
        ∑ G ∈ after L W F, hitWeight m (W ∪ F) G := by
  have s := sum_cover (pairs L W) (front L W) (after L W)
    (fun i => weight p W (duo i)) (fun F G =>
      ((1+p)^m)^2 * (hitWeight m W F * hitWeight m (W ∪ F) G))
    Prod.mk (fun _ _ _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)))
    (by
      rintro ⟨F,G⟩ h
      obtain ⟨d,ne,b,touch,r⟩ := mem_filter.mp h
      obtain ⟨f,g⟩ := mem_product.mp d
      refine ⟨F,mem_filter.mpr ⟨f,touch⟩,G,mem_filter.mpr ⟨g,ne.symm,?_,r⟩,
        rfl,duo_price hp hm (unif _ f) (unif _ g) ne W⟩
      rw [inter_comm]; exact b)
  simpa only [← mul_sum] using s

end
end Round2.Rule
