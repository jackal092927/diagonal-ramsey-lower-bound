module

public import Round2.Packet

@[expose] public section

namespace Round2.Packet
open Finset Real
open scoped Classical
noncomputable section
variable {α β γ : Type} {A : Packet α} {B : Packet β}
  {x : α} {y : β} {r p q : ℝ}

def point (x : α) (r : ℝ) : Packet α :=
  ⟨{(x,max 0 r)},by intro a ha; rw [mem_singleton.mp ha]; exact le_max_left _ _⟩

theorem point_mass (x : α) (hr : 0 ≤ r) : (point x r).mass = r := by
  simp [point,mass,max_eq_right hr]

theorem point_pay (x : α) (r : ℝ) : (point x r).Pays x r :=
  ⟨_,mem_singleton_self _,rfl,le_max_right _ _⟩

def send (A : Packet α) (f : α → β) (r : ℝ) : Packet β :=
  tab A.rows (fun a => f a.1) (fun a => max 0 r * a.2)
    (fun a ha => mul_nonneg (le_max_left _ _) (A.pos a ha))

theorem send_mass (A : Packet α) (f : α → β) (hr : 0 ≤ r) :
    (A.send f r).mass ≤ r*A.mass := by
  unfold send
  refine (tab_mass _ _ _ _).trans ?_
  rw [mass,mul_sum,max_eq_right hr]

theorem Pays.send (h : A.Pays x p) (f : α → β) (hr : 0 ≤ r) : (A.send f r).Pays (f x) (r*p) := by
  obtain ⟨a,ha,rfl,l⟩ := h
  refine (tab_pay a ha).weaken ?_
  rw [max_eq_right hr]
  exact mul_le_mul_of_nonneg_left l hr

def pair (A : Packet α) (B : Packet β) (f : α → β → γ) : Packet γ :=
  tab (A.rows ×ˢ B.rows) (fun a => f a.1.1 a.2.1) (fun a => a.1.2 * a.2.2)
    (fun _ h => mul_nonneg (A.pos _ (mem_product.mp h).1) (B.pos _ (mem_product.mp h).2))

theorem pair_mass (A : Packet α) (B : Packet β) (f : α → β → γ) :
    (A.pair B f).mass ≤ A.mass*B.mass := by
  unfold pair
  refine (tab_mass _ _ _ _).trans ?_
  rw [sum_product,mass,mass,sum_mul]
  exact sum_le_sum fun a _ => by rw [mul_sum]

theorem Pays.pair (a : A.Pays x p) (b : B.Pays y q) (f : α → β → γ) (hq : 0 ≤ q) :
    (A.pair B f).Pays (f x y) (p*q) := by
  obtain ⟨i,hi,rfl,s⟩ := a
  obtain ⟨j,hj,rfl,t⟩ := b
  exact (tab_pay (i,j) (mem_product.mpr ⟨hi,hj⟩)).weaken (mul_le_mul s t hq (A.pos _ hi))

def forest (A : Packet α) (full : Bool) : Packet (Finset α) :=
  tab (if full then A.rows.powerset else A.rows.powerset.erase ∅)
    (fun t => t.image Prod.fst) (fun t => ∏ a ∈ t, a.2) (by
    intro t ht
    have sub : t ⊆ A.rows := by
      split at ht
      · exact mem_powerset.mp ht
      · exact mem_powerset.mp (mem_erase.mp ht).2
    exact prod_nonneg fun a ha => A.pos _ (sub ha))

theorem forest_all (A : Packet α) :
    ∑ t ∈ A.rows.powerset, (∏ a ∈ t, a.2) ≤ exp A.mass := by
  have e := Finset.prod_add (fun a : α × ℝ => a.2) (fun _ => 1) A.rows
  simp only [prod_const_one,mul_one] at e
  rw [← e,mass,exp_sum]
  exact prod_le_prod₀ (fun a ha => add_nonneg (A.pos _ ha) zero_le_one)
    (fun _ _ => Real.add_one_le_exp _)

theorem forest_mass (A : Packet α) : (A.forest true).mass ≤ exp A.mass :=
  (tab_mass _ _ _ _).trans A.forest_all

theorem positive_mass (A : Packet α) : (A.forest false).mass ≤ exp A.mass - 1 := by
  unfold forest
  refine (tab_mass _ _ _ _).trans ?_
  have a := A.forest_all
  rw [← add_sum_erase _ _ (empty_mem_powerset A.rows),prod_empty] at a
  exact le_sub_iff_add_le'.mpr a

theorem forest_pay {I : Type} {full : Bool} (s : Finset I) (f : I → α) (w : I → ℝ)
    (inj : Set.InjOn f ↑s) (hn : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, A.Pays (f i) (w i)) (hf : full = true ∨ s.Nonempty) :
    (A.forest full).Pays (s.image f) (∏ i ∈ s, w i) := by
  have chooseRow (i : ↥s) : ∃ a ∈ A.rows, a.1 = f i.val ∧ w i.val ≤ a.2 := h i i.property
  choose g hg using chooseRow
  have ig : Function.Injective g := by
    intro i j e
    exact Subtype.ext (inj i.property j.property
      ((hg i).2.1.symm.trans ((congrArg Prod.fst e).trans (hg j).2.1)))
  let T := s.attach.image g
  have t : T ∈ A.rows.powerset := mem_powerset.mpr (image_subset_iff.mpr fun i _ => (hg i).1)
  have mem : T ∈ (if full then A.rows.powerset else A.rows.powerset.erase ∅) := by
    split
    · exact t
    · rename_i no
      obtain ⟨i,hi⟩ := hf.resolve_left no
      exact mem_erase.mpr ⟨(show T.Nonempty from ⟨g ⟨i,hi⟩,mem_image_of_mem g
        (mem_attach s ⟨i,hi⟩)⟩).ne_empty,t⟩
  have eq : T.image Prod.fst = s.image f := by
    unfold T
    rw [image_image,show Prod.fst ∘ g = f ∘ Subtype.val from funext fun i => (hg i).2.1,
      ← image_image,attach_image_val]
  rw [← eq]
  refine (tab_pay T mem).weaken ?_
  unfold T
  rw [prod_image ig.injOn,← prod_attach s w]
  exact prod_le_prod₀ (fun i _ => hn _ i.property) fun i _ => (hg i).2.2

end
end Round2.Packet
