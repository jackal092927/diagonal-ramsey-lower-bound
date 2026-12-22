module

public import Round2.ForestCover
public import Round2.FeeSplit

@[expose] public section

namespace Round2
open Finset Packet Real
open scoped Classical
noncomputable section
namespace Catalog
variable {E : Type}

theorem gather_pay {X : Finset E} {Y : E → Finset (Finset E)} {G : E → Finset E → Catalog E}
    {v : E} {F : Finset E} {Q : Prop} {x : Side E} {p : ℝ}
    (h : v ∈ X) (f : F ∈ Y v) (pay : ((G v F).part Q).Pays x p) :
    ((gather X Y G).part Q).Pays x p := by
  unfold part at pay ⊢
  split at pay <;> rename_i q
  · rw [if_pos q]
    exact pick_pay h (pick_pay f pay)
  · rw [if_neg q]
    exact pick_pay h (pick_pay f pay)

end Catalog

namespace Params.Frame
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E} {i j : ℕ}
  {T : Catalog u.E} (f : u.Frame B U W d w) (b : u.BranchInputs p ε B U) (c : Cert x p)
include f b c

theorem branch_pay (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) (off : d.offPath i)
    (cov : T.Covers d (u.subtreeFee p d) (d.tree.children i)) :
    ((u.branch p U B d.test (d.tree.color i) (d.tree.link i) (d.tree.block i) T).part
      (d.clearAt i)).Pays (d.side i) (u.subtreeFee p d i) := by
  have n := u.factor_nn c
  have nn := u.subtree_nn c d
  have inj := Aux.Marking.side_inj f.occ (Subset.refl (d.tree.children i))
  have nz := prod_nonneg (s := d.tree.children i) (fun j _ => nn j)
  rw [← Aux.Marking.stamp_side hi hn,f.inside hi p]
  unfold Catalog.part
  split
  · rename_i cl
    obtain ⟨no,children⟩ := (d.clear_iff i hi).mp cl
    rw [show (i ∈ d.tagged) = False from eq_false no]
    have lim := f.clean_fee b c hi hn off cl
    by_cases empty : d.tree.children i = ∅
    · rw [empty,image_empty,prod_empty,mul_one]
      rw [empty,card_empty] at lim
      exact ((point_pay _ _).left _).weaken lim
    · have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      have a := f.occ.arity i hi
      rw [f.arity] at a
      have hf : u.f < u.s.m := by have := b.half; omega
      have le := lim.trans (mul_le_mul_of_nonneg_left (branch_mono b.num pos a.le hf) n)
      have paid := Catalog.clean_pay cov inj nn (Finset.nonempty_iff_ne_empty.mpr empty) children
      exact ((paid.send _ (mul_nonneg n (branch_nn ..))).right _).weaken
        (mul_le_mul_of_nonneg_right le nz)
  · rename_i bad
    rw [f.plain b hi (fun h => bad h.2),Aux.Marking.tagRate,if_neg hn]
    by_cases tag : i ∈ d.tagged
    · rw [if_pos tag,show (i ∈ d.tagged) = True from eq_true tag]
      exact ((Catalog.all_pay cov inj nn).send _
        (mul_nonneg n (by positivity : (0:ℝ) ≤ 1/(p.labels:ℝ)))).left _
    · rw [if_neg tag,show (i ∈ d.tagged) = False from eq_false tag]
      have active : ¬∀ j ∈ d.tree.children i, d.clearAt j :=
        fun h => bad ((d.clear_iff i hi).mpr ⟨tag,h⟩)
      exact (((Catalog.mixed_pay cov inj nn active).send _ n).right _).weaken
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right n
          (sub_le_self _ (by positivity))) nz)

theorem side_pay {n : ℕ} (hj : j ∈ d.tree.children i) (off : d.offPath j)
    (le : (d.tree.down j).card ≤ n) :
    ((u.sides p U B d.test n (d.tree.block i) (d.tree.color i)).part
      (d.clearAt j)).Pays (d.side j) (u.subtreeFee p d j) := by
  induction n generalizing i j with
  | zero =>
    have pc := card_pos.mpr (show (d.tree.down j).Nonempty from
      ⟨j,Tree.self_down (mem_filter.mp hj).1⟩)
    omega
  | succ n ih =>
    obtain ⟨a,g,eq⟩ := mem_filter.mp hj
    have v := (f.occ.parent j a g).2.2.1
    rw [eq] at v
    have y : d.tree.block j ∈ u.options U (d.tree.link j) :=
      mem_filter.mpr ⟨f.blocks j a,(f.occ.valid j a).2,(mem_sdiff.mp (f.occ.entry j a g).1).1⟩
    rw [sides]
    apply Catalog.gather_pay v y
    rw [f.occ.color_child hj]
    apply f.branch_pay b c a g off
    intro l hl
    have q : d.offPath l := fun h => off (Tree.below_trans (Tree.child_down hl) h)
    exact ih hl q (by have := f.occ.down_lt a hl; omega)

end Params.Frame
end
end Round2
