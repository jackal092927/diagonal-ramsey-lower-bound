module

public import Round2.Replacement

@[expose] public section
namespace Round2

open Finset
variable {E : Type} [DecidableEq E] {t : Tree E} {r mark : ℕ}
  {P : Test E} {w y z : Data E} {U W Y I : Finset E}

def Agree (I : Finset E) (w y : Data E) : Prop :=
  ∀ e ∈ I, w.color e = y.color e ∧ w.weight e = y.weight e ∧ w.tag e = y.tag e

def Local (I : Finset E) (G : Data E → Prop) : Prop :=
  ∀ ⦃w y⦄, Agree I w y → G w → G y

def splice (I : Finset E) (y z : Data E) : Data E where
  color v := if v ∈ I then y.color v else z.color v
  weight v := if v ∈ I then y.weight v else z.weight v
  tag v := if v ∈ I then y.tag v else z.tag v

theorem splice_in : Agree I (splice I y z) y := by
  intro v hv
  simp [splice, hv]

theorem splice_out : Agree (U \ I) (splice I y z) z := by
  intro v hv
  simp [splice, (mem_sdiff.mp hv).2]

namespace Tree

theorem Occurs.localize (o : t.Occurs P w U W) (h : Agree (t.support ∪ W) w y) :
    t.Occurs P y U W := by
  have hg : ∀ i ∈ t.nodes, ∀ x ∈ t.group i, x ∈ t.support ∪ W :=
    fun i hi x hx => mem_union_left _ (mem_biUnion.mpr ⟨i, hi, (mem_sdiff.mp hx).1⟩)
  have hl : ∀ i ∈ t.nodes, i ≠ 0 → t.link i ∈ t.support ∪ W :=
    fun i hi hn => hg i hi _ (o.entry i hi hn).1
  refine ⟨o.root, o.size, o.valid, o.arity, o.parent, o.links, o.distinct, o.meet,
    ?_, ?_, ?_, o.hits.trans (card_le_card ?_), o.one⟩
  · intro i hi x hx
    exact (h x (hg _ hi _ hx)).1.symm.trans (o.mono _ hi _ hx)
  · intro i hi hn
    obtain ⟨he, hf, hm⟩ := o.entry _ hi hn
    rw [← (h _ (hl i hi hn)).2.1]
    refine ⟨he, hf, ?_⟩
    intro x hx ne
    rw [← (h _ (hg _ hi _ hx)).2.1]
    exact hm _ hx ne
  · intro ht x hx
    rw [← (h _ (hg _ o.root _ hx)).2.1]
    exact o.stop ht _ hx
  · intro i hi
    obtain ⟨hm, h0, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, h0, (h _ (hl i hm h0)).2.2.symm.trans he⟩

/-- Thresholds and colours are exposed. Every tested coordinate is fresh. -/
def Trial (y z : Data E) (v : E) (Y : Finset E) : Prop :=
  ∀ x ∈ Y.erase v, z.color x = y.color v ∧ y.weight v < z.weight x

/-- One joint family for the fixed marked tree. The degree test can restrict
which links are eligible, without changing the selected-tree comparison. -/
def Joint (t : Tree E) (P : Test E) (U W : Finset E) (mark : ℕ)
    (eligible : E → Prop) (y z : Data E) : Prop :=
  ∀ r Y, eligible (t.link r) → t.Candidate P y U W mark r Y → ¬ Trial y z (t.link r) Y

theorem Candidate.transfer (o : t.Occurs P w U W) (hy : Agree (t.support ∪ W) w y)
    (a : t.Candidate P y U W mark r Y) : t.Candidate P w U W mark r Y := by
  refine ⟨a.node, a.nonroot, a.off, ?_, a.valid, a.inside, a.large, a.overlap, a.earlier⟩
  intro i hi hb
  have hn : i ≠ 0 := by
    have le := hb.le o
    have h := a.nonroot
    omega
  have hl := (mem_sdiff.mp (o.entry i hi hn).1).1
  rw [(hy _ (mem_union_left _ (mem_biUnion.mpr ⟨_, hi, hl⟩))).2.2]
  exact a.clean _ hi hb

theorem Candidate.fires_of_trial (o : t.Occurs P w U W)
    (hy : Agree (t.support ∪ W) w y) (hz : Agree (U \ (t.support ∪ W)) w z)
    (a : t.Candidate P y U W mark r Y) (f : Trial y z (t.link r) Y) :
    Fires w (t.link r) Y := by
  have hl := (mem_sdiff.mp (o.entry _ a.node a.nonroot).1).1
  have hp := hy _ (mem_union_left _ (mem_biUnion.mpr ⟨_, a.node, hl⟩))
  intro x hx ne
  have hm := mem_erase.mpr ⟨ne, hx⟩
  have ho := hz _ (a.fresh hm)
  rw [hp.1, hp.2.1, ho.1, ho.2.1]
  exact f x hm

/-- The smaller variable set is strict even when the hit is a shared link. -/
theorem Occurs.strict (o : t.Occurs P w U W) :
    U \ (t.support ∪ W) ⊂ U := by
  obtain ⟨m, hm, v, hv, _⟩ := o.exists_mark
  refine ⟨sdiff_subset, fun hs => ?_⟩
  exact (mem_sdiff.mp (hs ((o.valid _ hm).2 hv))).2
    (mem_union_left _ (mem_biUnion.mpr ⟨m, hm, hv⟩))

/-- Review (A). R encodes the good event with old-family avoidance on the
indicated set. Selection is never used as conditioning on the right. -/
theorem inclusion_A (R : Finset E → Data E → Prop)
    (res : ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ s, R B s → R A s)
    (loc : ∀ A, Local A (R A)) (eligible : E → Prop) (m : t.Marked mark W)
    (h : R (U \ W) (splice (t.support ∪ W) y z))
    (sel : t.Selected P (splice (t.support ∪ W) y z) U W) :
    t.Occurs P y U W ∧ R (U \ (t.support ∪ W)) z ∧ t.Joint P U W mark eligible y z := by
  have sub : U \ (t.support ∪ W) ⊆ U \ W := by
    intro x hx
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu, fun he => hn (mem_union_right _ he)⟩
  refine ⟨sel.1.localize splice_in, loc _ splice_out (res sub _ h), ?_⟩
  intro r Y _ a f
  exact sel.avoid m r Y (a.transfer sel.1 splice_in)
    (a.fires_of_trial sel.1 splice_in splice_out f)

end Tree
end Round2
