module

public import Round2.BranchCover

@[expose] public section

namespace Round2.Params.Frame
open Finset Packet Real
open scoped Classical
noncomputable section
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E} {i h n : ℕ}
  (f : u.Frame B U W d w) (b : u.BranchInputs p ε B U) (c : Cert x p)

theorem join_pay (c : Cert x p) (hn : i ≠ 0) {Q : Packet (Stamp u.E)} {r : ℝ}
    (pay : Q.Pays (d.stamp (d.tree.above i)) r) :
    (u.joinPath p (u.factor p) (d.tree.link i) Q).Pays (d.context i)
      (u.factor p * d.tagRate p i * r) := by
  have a := u.factor_nn c
  rw [Aux.Marking.context,Aux.Marking.via,if_neg hn,Aux.Marking.tagRate,if_neg hn]
  by_cases tag : i ∈ d.tagged
  · rw [if_pos tag,show (i ∈ d.tagged) = True from eq_true tag]
    exact (pay.send _ (mul_nonneg a (by positivity : (0:ℝ) ≤ 1/(p.labels:ℝ)))).left _
  · rw [if_neg tag,show (i ∈ d.tagged) = False from eq_false tag]
    exact (pay.send _ (mul_nonneg a (sub_nonneg.mpr (tags_le c)))).right _

include f b c

theorem side_group (size : d.tree.nodes.card ≤ h) {J : Finset ℕ}
    (s : J ⊆ d.tree.children i) (off : ∀ j ∈ J, d.offPath j) :
    ((u.sides p U B d.test h (d.tree.block i) (d.tree.color i)).all.forest true).Pays
      (J.image d.side) (∏ j ∈ J, u.subtreeFee p d j) := by
  refine Catalog.all_pay ?_ (Aux.Marking.side_inj f.occ s) (u.subtree_nn c d)
  intro j hj
  exact f.side_pay b c (s hj) (off j hj) ((card_le_card (filter_subset _ _)).trans size)

theorem path_pay (size : d.tree.nodes.card ≤ h) (hi : i ∈ d.tree.nodes)
    (onPath : d.tree.Below i d.mark) (le : (d.tree.above i).card ≤ n) :
    (u.path p U B d.test h n (d.tree.block i) (d.tree.color i)).Pays
      (d.context i) (u.outsideFee p d i) := by
  have base (l : ℕ) : (u.path p U B d.test h l (d.tree.block 0) (d.tree.color 0)).Pays
      (d.context 0) (u.outsideFee p d 0) := by
    have zz : d.context 0 = (none,∅) := by
      simp [Aux.Marking.context,Aux.Marking.via,Aux.Marking.stamp,Tree.above,f.occ.root_down]
    rw [zz,f.outside_root p]
    cases l with
    | zero => rw [path]; exact point_pay _ _
    | succ l => rw [path]; exact (point_pay _ _).left _
  induction n generalizing i with
  | zero =>
    by_cases z : i = 0
    · subst i; exact base _
    have lt := f.above_lt (show i ∈ d.tree.children (d.tree.parent i) from
      mem_filter.mpr ⟨hi,z,rfl⟩)
    omega
  | succ n ih =>
    by_cases z : i = 0
    · subst i; exact base _
    let j := d.tree.parent i
    have hj : i ∈ d.tree.children j := mem_filter.mpr ⟨hi,z,rfl⟩
    have ph := f.occ.parent _ hi z
    have v := (mem_sdiff.mp (f.occ.entry _ hi z).1).1
    have Y : d.tree.block j ∈ u.options U (d.tree.link i) :=
      mem_filter.mpr ⟨f.blocks _ ph.1,(f.occ.valid _ ph.1).2,ph.2.2.1⟩
    have up := ih ph.1 (path_parent hi z onPath) (Nat.lt_succ_iff.mp ((f.above_lt hj).trans_le le))
    have sides := f.side_group b c size (erase_subset i (d.tree.children j))
      (f.occ.siblings_off hj onPath f.mark.1)
    have pay := sides.pair up (Stamp.combine d.test (d.tree.block j)
      (d.tree.color j) {d.tree.link i}) (u.outside_nn c d j)
    have eq := Aux.Marking.stamp_up f.occ hi z
    dsimp only at eq
    dsimp only [j] at pay
    rw [eq] at pay
    rw [path,f.outside b hi z onPath,f.occ.color_parent hi z]
    exact (pick_pay v (pick_pay Y (join_pay c z pay))).right _

theorem library_pay (size : d.tree.nodes.card ≤ h) :
    (u.library p U B d.test W h).Pays d.signature (u.treeFee p d) := by
  obtain ⟨m,v,hv,hw⟩ := f.mark
  have Y : d.tree.block d.mark ∈ u.options U v :=
    mem_filter.mpr ⟨f.blocks _ m,(f.occ.valid _ m).2,hv⟩
  have up := f.path_pay b c size m .top
    (show (d.tree.above d.mark).card ≤ h from (card_le_card sdiff_subset).trans size)
  have sides := f.side_group b c size (Subset.refl (d.tree.children d.mark)) (f.occ.child_off m)
  have pay := sides.pair up (Stamp.combine d.test (d.tree.block d.mark)
    (d.tree.color d.mark) ∅) (u.outside_nn c d d.mark)
  rw [Aux.Marking.stamp_full m] at pay
  rw [f.whole b]
  exact pick_pay (mem_univ (d.tree.color d.mark))
    (pick_pay hw (pick_pay Y (pay.send id (div_nonneg c.zpos.le (Nat.cast_nonneg _)))))

end
end Round2.Params.Frame
