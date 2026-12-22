module

public import Round2.Pieces
public import Round2.PathBound

@[expose] public section

namespace Round2
open Finset Packet Real MeasureTheory
open scoped Classical
noncomputable section

namespace Aux.Marking
variable {E : Type} (d : Marking E)
def clearAt (i : ℕ) := ∀ j ∈ d.tree.nodes, d.tree.Below i j → j ∉ d.tagged
def offPath (i : ℕ) := ¬ d.tree.Below i d.mark
def tagRate (p : Rates) (i : ℕ) :=
  if i = 0 then (1:ℝ) else if i ∈ d.tagged then 1/(p.labels:ℝ) else 1-1/(p.labels:ℝ)

theorem clear_iff (i : ℕ) (hi : i ∈ d.tree.nodes) :
    d.clearAt i ↔ i ∉ d.tagged ∧ ∀ j ∈ d.tree.children i, d.clearAt j := by
  constructor
  · exact fun h => ⟨h i hi .top,fun _ hj k hk g =>
      h k hk (Tree.below_trans (Tree.child_down hj) g)⟩
  · rintro ⟨n,r⟩ k hk h
    rcases Tree.first_child h with rfl | ⟨j,hj,m⟩
    · exact n
    exact r j hj k hk m

end Aux.Marking

namespace Params
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E} {i : ℕ}

structure Frame (u : Params) (B : Finset (Aux u.E)) (U W : Finset u.E)
    (d : Aux.Marking u.E) (w : Data u.E) : Prop where
  occ : d.tree.Occurs d.test w U W
  mark : d.tree.Marked d.mark W
  test : d.test ∈ u.allTests
  blocks : ∀ i ∈ d.tree.nodes, d.tree.block i ∈ u.K.blocks
  arity : d.test.arity = u.f
  tag : d.test.tag ∈ Ico 1 (u.labels+1)
  tags : d.tree.tagged w d.test.tag = d.tagged
  charge : ∀ i ∈ d.tree.nodes, i ≠ 0 →
    (d.tree.link i ∈ d.Q ↔ d.offPath i ∧ d.clearAt i ∧ Aux.cool u.K B (d.tree.link i))
  cost : ∀ i ∈ d.tree.nodes, i ≠ 0 → d.tree.link i ∈ d.Q →
    d.attachmentCost u.s u.labels i = (tagLaw u.labels).real (d.tagSet i) *
      u.attachmentPrice U (d.tree.link i) (d.tree.block i) (d.tree.children i).card

theorem get_frame (b : u.BranchInputs p ε B U)
    (D : Aux.Table u.K B u.allTests U W) (h : d ∈ D.trees) :
    ∃ w, u.Frame B U W d w := by
  obtain ⟨w,⟨o,_⟩,tags⟩ := D.realized h
  obtain ⟨v,_,a,j⟩ := test_data D b.num h
  refine ⟨w,o,?_,?_,fun i hi => (v _).mp (o.valid i hi).1,a,j,tags,?_,
    fun _ hi hn => attachment_eq D b.num b.space b.count h hi hn⟩
  · obtain ⟨_,_,_,_,_,_,mark,rfl⟩ := D.real d h
    exact mark
  · obtain ⟨_,hp,_,_,_,_,_,rfl⟩ := D.real d h
    exact hp
  · have eq : d.Q = (Aux.Marking.qualified u.K B d.tree d.mark d.tagged).image d.tree.link := by
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := D.real d h
      rfl
    intro i hi hn
    rw [eq]
    constructor
    · intro hq
      obtain ⟨j,hj,g⟩ := mem_image.mp hq
      obtain ⟨l,n,hc⟩ := mem_filter.mp hj
      exact o.links _ l n i hi hn g ▸ hc
    · exact fun r => mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hn,r⟩,rfl⟩

def fee (u : Params) (p : Rates) (d : Aux.Marking u.E) (i : ℕ) :=
  u.factor p * (if i = 0 then 1 else d.attachmentCost u.s u.labels i)

def subtreeFee (u : Params) (p : Rates) (d : Aux.Marking u.E) (i : ℕ) :=
  ∏ j ∈ d.tree.down i, u.fee p d j

def outsideFee (u : Params) (p : Rates) (d : Aux.Marking u.E) (i : ℕ) :=
  d.tagRate p i * ∏ j ∈ d.tree.above i, u.fee p d j

def treeFee (u : Params) (p : Rates) (d : Aux.Marking u.E) :=
  (u.s.m:ℝ) * ∏ j ∈ d.tree.nodes, u.fee p d j

theorem fee_nn (u : Params) (c : Cert x p) (d : Aux.Marking u.E) (i : ℕ) : 0 ≤ u.fee p d i := by
  apply mul_nonneg (u.factor_nn c)
  split
  · exact zero_le_one
  exact mul_nonneg (mul_nonneg measureReal_nonneg (exp_pos _).le) (averaged_nn _ _)

theorem subtree_nn (u : Params) (c : Cert x p) (d : Aux.Marking u.E) (i : ℕ) :
    0 ≤ u.subtreeFee p d i := prod_nonneg fun _ _ => u.fee_nn c _ _

theorem outside_nn (u : Params) (c : Cert x p) (d : Aux.Marking u.E) (i : ℕ) :
    0 ≤ u.outsideFee p d i := by
  refine mul_nonneg ?_ (prod_nonneg fun _ _ => u.fee_nn c _ _)
  unfold Aux.Marking.tagRate
  split
  · exact zero_le_one
  split
  · positivity
  exact sub_nonneg.mpr (tags_le c)

namespace Frame
variable (f : u.Frame B U W d w) (b : u.BranchInputs p ε B U)
include f b

theorem tag_fee (hn : i ≠ 0) :
    (tagLaw u.labels).real (d.tagSet i) = d.tagRate p i := by
  letI : NeZero u.labels := ⟨b.num.tags⟩
  rw [Aux.Marking.tag_price f.tag,Aux.Marking.tagRate,if_neg hn,b.labels]

theorem plain (hi : i ∈ d.tree.nodes) (h : ¬(d.offPath i ∧ d.clearAt i)) :
    u.fee p d i = u.factor p * d.tagRate p i := by
  by_cases z : i = 0
  · simp [fee,z,Aux.Marking.tagRate]
  have no : d.tree.link i ∉ d.Q := fun g => h
    ⟨((f.charge i hi z).mp g).1,((f.charge i hi z).mp g).2.1⟩
  rw [fee,if_neg z,Aux.Marking.uncharged no,f.tag_fee b z]

theorem clean_fee (c : Cert x p) (hi : i ∈ d.tree.nodes) (hn : i ≠ 0) (off : d.offPath i) (cl : d.clearAt i) :
    u.fee p d i ≤ u.factor p *
      u.branchPrice B U (d.tree.link i) (d.tree.block i) (d.tree.children i).card := by
  have eq : u.fee p d i = u.factor p * (d.tagRate p i *
      u.branchPrice B U (d.tree.link i) (d.tree.block i) (d.tree.children i).card) := by
    by_cases cool : Aux.cool u.K B (d.tree.link i)
    · rw [fee,if_neg hn,f.cost i hi hn ((f.charge _ hi hn).mpr ⟨off,cl,cool⟩),
        f.tag_fee b hn,branchPrice,if_pos cool]
    · rw [fee,if_neg hn,Aux.Marking.uncharged (fun h => cool ((f.charge _ hi hn).mp h).2.2),
        f.tag_fee b hn,branchPrice,if_neg cool,mul_one]
  rw [eq,Aux.Marking.tagRate,if_neg hn,if_neg (cl _ hi .top)]
  have z : 0 ≤ u.factor p := by
    unfold factor
    exact div_nonneg c.zpos.le (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (branch_nn ..)
    (sub_le_self _ (by positivity))) z

end Frame
end Params
end
end Round2
