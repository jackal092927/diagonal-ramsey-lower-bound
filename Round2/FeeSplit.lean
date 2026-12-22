module

public import Round2.Fees

@[expose] public section

namespace Round2.Params.Frame
open Finset Real Packet
open scoped Classical
noncomputable section

variable {u : Params} {p : Rates} {ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E} {i j : ℕ}
  (f : u.Frame B U W d w) (b : u.BranchInputs p ε B U)
include f

theorem inside (hi : i ∈ d.tree.nodes) (p : Rates) :
    u.subtreeFee p d i = u.fee p d i * ∏ j ∈ d.tree.children i, u.subtreeFee p d j :=
  f.occ.prod_inside hi _

omit f in
theorem path_parent (hi : i ∈ d.tree.nodes) (hn : i ≠ 0)
    (onPath : d.tree.Below i d.mark) : d.tree.Below (d.tree.parent i) d.mark :=
  Tree.below_trans (Tree.child_down (mem_filter.mpr ⟨hi,hn,rfl⟩)) onPath

theorem outside_root (p : Rates) : u.outsideFee p d 0 = 1 := by
  simp [outsideFee,Tree.above,f.occ.root_down,Aux.Marking.tagRate]

theorem above_lt (h : j ∈ d.tree.children i) :
    (d.tree.above i).card < (d.tree.above j).card := by
  obtain ⟨hj,hn,hp⟩ := mem_filter.mp h
  have hi := (f.occ.parent _ hj hn).1
  rw [hp] at hi
  have le := f.occ.down_lt hi h
  unfold Tree.above
  rw [card_sdiff_of_subset (show d.tree.down i ⊆ d.tree.nodes from filter_subset _ _),
    card_sdiff_of_subset (show d.tree.down j ⊆ d.tree.nodes from filter_subset _ _)]
  have := card_le_card (show d.tree.down i ⊆ d.tree.nodes from filter_subset _ _)
  omega

include b

theorem outside (hi : i ∈ d.tree.nodes) (hn : i ≠ 0)
    (onPath : d.tree.Below i d.mark) :
    let j := d.tree.parent i
    u.outsideFee p d i = (u.factor p * d.tagRate p i) *
      ((∏ k ∈ (d.tree.children j).erase i, u.subtreeFee p d k) * u.outsideFee p d j) := by
  intro j
  have hj := (f.occ.parent _ hi hn).1
  rw [outsideFee,f.occ.above_split hi hn,
    f.occ.prod_around hj (erase_subset _ _),f.plain b hj (fun a => a.1 (path_parent hi hn onPath))]
  unfold subtreeFee outsideFee
  dsimp only [j]
  ring

theorem whole :
    u.treeFee p d = (p.z/u.degreeMaximal) *
      ((∏ k ∈ d.tree.children d.mark, u.subtreeFee p d k) * u.outsideFee p d d.mark) := by
  have hi := f.mark.1
  have eq := f.occ.prod_around hi (Subset.refl (d.tree.children d.mark)) (u.fee p d)
  rw [← Tree.full_split hi,f.plain b hi (fun a => a.1 .top)] at eq
  rw [treeFee,eq]
  unfold subtreeFee outsideFee factor
  have pos := (Nat.cast_pos (α := ℝ)).mpr
    ((show 0 < 2 by decide).trans_le (u.counts b.num).large)
  have dp := (Nat.cast_pos (α := ℝ)).mpr b.degree
  field_simp

end
end Round2.Params.Frame
