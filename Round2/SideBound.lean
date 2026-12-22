module

public import Round2.CatalogSum

@[expose] public section

namespace Round2
open Finset Real Packet
open scoped Classical
noncomputable section

namespace Packet

theorem pick₂_mass {α β γ : Type} (s : Finset α) (t : α → Finset β) (P : α → β → Packet γ)
    (g : α → β → ℝ) (le : ∀ v ∈ s, ∀ Y ∈ t v, (P v Y).mass ≤ g v Y) :
    (pick s fun v => pick (t v) (P v)).mass ≤ ∑ v ∈ s, ∑ Y ∈ t v, g v Y :=
  (pick_mass _ _).trans (sum_le_sum fun v hv =>
    (pick_mass _ _).trans (sum_le_sum fun Y hy => le v hv Y hy))

end Packet

namespace Params
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U X : Finset u.E}

theorem sides_bound (c : Cert x p) (e : p.Margin ε) (b : u.BranchInputs p ε B U)
    (P : Test u.E) (h : ℕ) (hx : X ∈ u.K.blocks) (col : Bool) :
    u.Bounded p B X (u.sides p U B P h X col) := by
  induction h generalizing X col with
  | zero =>
    simp only [sides,Bounded,empty_mass,cleanCap,dirtyCap]
    split
    · exact ⟨c.goodA_pos.le,c.vpos.le⟩
    · exact ⟨c.broad_pos.le,c.broad_pos.le⟩
  | succ h ih =>
    rw [sides]
    constructor
    · refine le_trans ?_ (b.clean_sum c e hx)
      unfold Catalog.gather
      dsimp only
      apply pick₂_mass
      intro v _ Y hy
      exact clean_bound (ih (mem_filter.mp hy).1 _) c b P _ v
    · refine le_trans ?_ (b.dirty_sum c e hx)
      unfold Catalog.gather
      dsimp only
      apply pick₂_mass
      intro v _ Y hy
      exact dirty_bound (ih (mem_filter.mp hy).1 _) c P _ v U

theorem tags_le (c : Cert x p) : 1/(p.labels:ℝ) ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num) (Nat.one_le_cast.mpr (by have := c.tags; omega))
    |>.trans (by norm_num)

theorem joinPath_bound (c : Cert x p) {r : ℝ} (hr : 0 ≤ r)
    (v : u.E) (Q : Packet (Stamp u.E)) :
    (u.joinPath p r v Q).mass ≤ r * Q.mass := by
  unfold joinPath
  refine (both_mass _ _).trans ((add_le_add (send_mass _ _ (mul_nonneg hr (by positivity)))
    (send_mass _ _ (mul_nonneg hr (sub_nonneg.mpr (tags_le c))))).trans ?_)
  exact le_of_eq (by ring)

theorem context_cost (c : Cert x p) (e : p.Margin ε) (b : u.BranchInputs p ε B U)
    (v : u.E) :
    ∑ Y ∈ u.options U v,
      (exp (p.goodA+p.v) + u.bump p B Y) * (1+pathMax p) ≤
      (u.degreeMaximal:ℝ) * exp (p.a+p.v) * (1+pathMax p) := by
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.opt_sum v (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left e.path (by positivity))) (add_nonneg zero_le_one c.pathMax_nn)

end Params
end
end Round2
