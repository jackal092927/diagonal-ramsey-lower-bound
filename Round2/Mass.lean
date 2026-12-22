module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The mass and the positive-part functional of Step 3. -/
namespace Round2
open Finset
variable {A E : Type} [DecidableEq E] [Fintype E]
noncomputable section

def mass (q : A → ℝ) (B : Finset A) := ∑ a ∈ B, q a

def fiberMass (p : A → E) (q : A → ℝ) (B : Finset A) (v : E) :=
  ∑ a ∈ B with p a = v, q a

def psi (p : A → E) (q : A → ℝ) (τ : ℝ) (B : Finset A) :=
  ∑ v, max (fiberMass p q B v - τ) 0

variable {p : A → E} {q : A → ℝ} {τ : ℝ} {B C : Finset A}

@[simp] theorem psi_empty (p : A → E) (q : A → ℝ) (h : 0 ≤ τ) :
    psi p q τ ∅ = 0 := by
  simp [psi, fiberMass, max_eq_right (neg_nonpos.mpr h)]

omit [Fintype E] in
theorem fiberMass_mono (p : A → E) (hq : ∀ i, 0 ≤ q i) (h : C ⊆ B) (v : E) :
    fiberMass p q C v ≤ fiberMass p q B v := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun a _ _ => hq a)

theorem psi_loss (p : A → E) (hq : ∀ i, 0 ≤ q i) (τ : ℝ) (h : C ⊆ B) :
    psi p q τ B - psi p q τ C ≤ mass q B - mass q C := by
  unfold mass
  rw [← sum_fiberwise B p, ← sum_fiberwise C p, psi, psi, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  change max (fiberMass p q B v - τ) 0 - max (fiberMass p q C v - τ) 0 ≤
    fiberMass p q B v - fiberMass p q C v
  have hv := fiberMass_mono p hq h v
  have hn := le_max_right (fiberMass p q C v - τ) (0 : ℝ)
  have hl := le_max_left (fiberMass p q C v - τ) (0 : ℝ)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

theorem psi_zero (p : A → E) (hq : ∀ i, 0 ≤ q i) (B : Finset A) :
    psi p q 0 B = mass q B := by
  unfold psi mass
  rw [← sum_fiberwise B p]
  refine sum_congr rfl fun v _ => ?_
  rw [sub_zero, max_eq_left (show 0 ≤ fiberMass p q B v from
    sum_nonneg (fun i _ => hq i))]
  rfl

theorem psi_le_mass (p : A → E) (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ τ) (B : Finset A) :
    psi p q τ B ≤ mass q B := by
  rw [← psi_zero p hq]
  exact sum_le_sum fun v _ => max_le_max (sub_le_sub_left ht _) le_rfl

omit [Fintype E] in
theorem heavy_mass (ht : 0 ≤ τ) (cap : ℕ) (hc : cap < (B.image p).card)
    (h : ∀ v ∈ B.image p, τ < fiberMass p q B v) : τ * cap ≤ mass q B := by
  have he : ∑ v ∈ B.image p, fiberMass p q B v = mass q B :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi) q
  calc
    _ ≤ τ * ((B.image p).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc.le) ht
    _ = ∑ _v ∈ B.image p, τ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := he ▸ sum_le_sum fun v hv => (h v hv).le

theorem drop_light (hq : ∀ i, 0 ≤ q i) {v : E} (hv : v ∈ B.image p)
    (hl : fiberMass p q B v ≤ τ) :
    ∃ C ⊂ B, psi p q τ C = psi p q τ B := by
  let C := B.filter fun a => p a ≠ v
  have hc : C ⊆ B := filter_subset _ _
  refine ⟨C, ⟨hc, ?_⟩, ?_⟩
  · obtain ⟨a, ha, e⟩ := mem_image.mp hv
    intro back
    exact (mem_filter.mp (back ha)).2 e
  · refine sum_congr rfl fun u _ => ?_
    by_cases e : u = v
    · subst u
      rw [max_eq_right (sub_nonpos.mpr ((fiberMass_mono p hq hc v).trans hl)),
        max_eq_right (sub_nonpos.mpr hl)]
    have hf : C.filter (fun i => p i = u) = B.filter (fun i => p i = u) := by
      ext i
      simp only [C, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => e (h.2.symm.trans he)⟩, h.2⟩⟩
    unfold fiberMass
    rw [hf]

omit [Fintype E] in
/-- Restricting away from I costs at most |I| times the maximum local mass.
There is no restriction on overlaps between the deleted events. -/
def retain (s : A → Finset E) (U : Finset E) (B : Finset A) :=
  B.filter fun a => s a ⊆ U

omit [Fintype E] in
theorem restrict_mass (s : A → Finset E) (hq : ∀ i, 0 ≤ q i) {U I : Finset E}
    (sub : ∀ a ∈ B, s a ⊆ U) {l : ℝ}
    (localMass : ∀ v ∈ I, (∑ a ∈ B with v ∈ s a, q a) ≤ l) :
    mass q B - mass q (retain s (U \ I) B) ≤ I.card * l := by
  classical
  let D := retain s (U \ I) B
  have hD : D ⊆ B := filter_subset _ _
  have he : mass q B - mass q D = ∑ a ∈ B \ D, q a :=
    sub_eq_iff_eq_add.mpr (sum_sdiff hD).symm
  rw [he]
  calc
    _ ≤ ∑ a ∈ B \ D, ∑ v ∈ I, if v ∈ s a then q a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hb, hn⟩ := mem_sdiff.mp ha
      have ex : ∃ v ∈ I, v ∈ s a := by
        by_contra! no
        exact hn (mem_filter.mpr ⟨hb, fun v hv =>
          mem_sdiff.mpr ⟨sub _ hb hv, fun h => no v h hv⟩⟩)
      obtain ⟨v, hv, hvs⟩ := ex
      calc
        _ = (if v ∈ s a then q a else 0) := (if_pos hvs).symm
        _ ≤ _ := single_le_sum (f := fun u => if u ∈ s a then q a else 0)
          (fun u _ => by split <;> simp [hq]) hv
    _ ≤ ∑ _v ∈ I, l := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
        (fun i _ _ => hq i)).trans (localMass v hv)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end
end Round2
