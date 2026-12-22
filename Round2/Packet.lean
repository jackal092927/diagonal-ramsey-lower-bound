module

public import Round2.Series
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! A finite weighted overcount. Contributions on different encodings of the
same payload may be kept. Equal pairs can be merged before the next step. -/
namespace Round2
open Finset
open scoped Classical
noncomputable section

structure Packet (α : Type) where
  rows : Finset (α × ℝ)
  pos : ∀ a ∈ rows, 0 ≤ a.2

namespace Packet
variable {α β γ : Type} {x : α} {y : β} {p q r : ℝ} {A : Packet α}

def mass (A : Packet α) := ∑ a ∈ A.rows, a.2

theorem nn (A : Packet α) : 0 ≤ A.mass := sum_nonneg A.pos

def Pays (A : Packet α) (x : α) (p : ℝ) := ∃ a ∈ A.rows, a.1 = x ∧ p ≤ a.2

theorem Pays.weaken (h : A.Pays x p) (l : q ≤ p) : A.Pays x q := by
  obtain ⟨a,ha,e,g⟩ := h
  exact ⟨a,ha,e,l.trans g⟩

theorem cover {I : Type} (s : Finset I) (f : I → α) (w : I → ℝ)
    (inj : Set.InjOn f ↑s) (h : ∀ i ∈ s, A.Pays (f i) (w i)) :
    ∑ i ∈ s, w i ≤ A.mass := by
  let g := fun i (a : α × ℝ) => if a.1 = f i then (a : α × ℝ).2 else 0
  refine le_trans (b := ∑ i ∈ s, ∑ a ∈ A.rows, g i a) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨a,ha,e,l⟩ := h i hi
    exact l.trans ((by simp [g,e] : a.2 ≤ g i a).trans
      (single_le_sum (f := g i) (fun z hz => ite_nonneg (A.pos _ hz) le_rfl) ha))
  · rw [sum_comm]
    apply sum_le_sum
    intro a ha
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have c : (s.filter (fun i => a.1 = f i)).card ≤ 1 :=
      card_le_one.mpr fun i hi j hj => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    exact mul_le_of_le_one_left (A.pos _ ha) (by exact_mod_cast c)

def tab (s : Finset β) (f : β → α) (w : β → ℝ) (h : ∀ b ∈ s, 0 ≤ w b) : Packet α :=
  ⟨s.image (fun b => (f b,w b)),by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact h b hb⟩

theorem tab_mass (s : Finset β) (f : β → α) (w : β → ℝ) (h) :
    (tab s f w h).mass ≤ ∑ b ∈ s, w b :=
  sum_image_le_of_nonneg (fun a ha => (tab s f w h).pos a ha)

theorem tab_pay {s : Finset β} {f : β → α} {w : β → ℝ} {h} (b : β) (hb : b ∈ s) :
    (tab s f w h).Pays (f b) (w b) :=
  ⟨_,mem_image_of_mem _ hb,rfl,le_rfl⟩

def pick (s : Finset α) (B : α → Packet β) : Packet β :=
  tab (s.sigma fun i => (B i).rows) (fun t => t.2.1) (fun t => t.2.2)
    (fun t ht => (B t.1).pos _ (mem_sigma.mp ht).2)

theorem pick_mass (s : Finset α) (B : α → Packet β) :
    (pick s B).mass ≤ ∑ i ∈ s, (B i).mass := by
  unfold pick
  refine (tab_mass _ _ _ _).trans ?_
  rw [sum_sigma]
  exact le_rfl

theorem pick_pay {s : Finset α} {B : α → Packet β} (hx : x ∈ s)
    (h : (B x).Pays y q) : (pick s B).Pays y q := by
  obtain ⟨b,hb,e,l⟩ := h
  exact ⟨_,mem_image_of_mem (a := (⟨x,b⟩ : Sigma fun _ : α => β × ℝ)) _
    (mem_sigma.mpr ⟨hx,hb⟩),e,l⟩

def both (A B : Packet α) : Packet α :=
  ⟨A.rows ∪ B.rows,fun z hz => (mem_union.mp hz).elim (A.pos z) (B.pos z)⟩

theorem both_mass (A B : Packet α) : (both A B).mass ≤ A.mass + B.mass := by
  have h := sum_union_inter (f := fun a : α × ℝ => a.2) (s₁ := A.rows) (s₂ := B.rows)
  have hn : 0 ≤ ∑ a ∈ A.rows ∩ B.rows, a.2 := sum_nonneg fun a ha => A.pos _ (mem_inter.mp ha).1
  exact (le_add_of_nonneg_right hn).trans h.le

theorem Pays.left (h : A.Pays x p) (B : Packet α) : (both A B).Pays x p := by
  obtain ⟨a,ha,e,l⟩ := h
  exact ⟨a,mem_union_left _ ha,e,l⟩

theorem Pays.right (h : A.Pays x p) (B : Packet α) : (both B A).Pays x p := by
  obtain ⟨a,ha,e,l⟩ := h
  exact ⟨a,mem_union_right _ ha,e,l⟩

def empty (α : Type) : Packet α := ⟨∅, by simp⟩

@[simp] theorem empty_mass (α : Type) : (empty α).mass = 0 := by simp [empty,mass]

end Packet
end
end Round2
