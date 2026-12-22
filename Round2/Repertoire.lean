module

public import Round2.TreeTerm

@[expose] public section

/-! Finite representatives for the minimization events. Tree fields outside
the node set need not be encoded. Only equality to the tested tag matters. -/
namespace Round2
open Finset
open scoped Classical
noncomputable section
variable {E V : Type} [DecidableEq E] [Fintype E] {w z : Data E}
  {K : Geometry E V} {B : Finset (Aux E)} {P : Test E} {U W : Finset E}

abbrev View (E : Type) := E → Bool × Prop × Prop × (E → Prop)

def Test.view (P : Test E) (w : Data E) : View E :=
  fun e => (w.color e,w.tag e = P.tag,P.p < w.weight e,fun a => w.weight e < w.weight a)

omit [Fintype E] [DecidableEq E] in
theorem Tree.view_tag (t : Tree E) (h : P.view w = P.view z) :
    t.tagged w P.tag = t.tagged z P.tag := by
  apply filter_congr
  intro i _
  exact and_congr_right fun _ => Iff.of_eq (congrArg (fun f : View E => (f (t.link i)).2.1) h)

omit [Fintype E] in
theorem Tree.Occurs.view {t : Tree E} (o : t.Occurs P w U W) (h : P.view w = P.view z) :
    t.Occurs P z U W := by
  have hc (e) : w.color e = z.color e := congrArg (fun f : View E => (f e).1) h
  have hh (e) : P.p < w.weight e ↔ P.p < z.weight e :=
    Iff.of_eq (congrArg (fun f : View E => (f e).2.2.1) h)
  have hl (e a) : w.weight e < w.weight a ↔ z.weight e < z.weight a :=
    Iff.of_eq (congrArg (fun f : View E => (f e).2.2.2 a) h)
  refine ⟨o.root,o.size,o.valid,o.arity,o.parent,o.links,o.distinct,o.meet,?_,?_,?_,?_,o.one⟩
  · exact fun i hi e he => (hc e).symm.trans (o.mono _ hi _ he)
  · intro i hi hn
    obtain ⟨a,b,c⟩ := o.entry i hi hn
    exact ⟨a,le_of_not_gt (fun r => b.not_gt ((hh _).mpr r)),fun e he ne =>
      (hl _ _).mp (c e he ne)⟩
  · exact fun a e he => (hh _).mp (o.stop a e he)
  · rw [← t.view_tag h]
    exact o.hits

omit [Fintype E] in
theorem Tree.Selected.view {t : Tree E} (o : t.Selected P w U W) (h : P.view w = P.view z) :
    t.Selected P z U W :=
  ⟨o.1.view h,fun _ r => o.2 _ (r.view h.symm)⟩

namespace Aux.Marking

structure Fits (K : Geometry E V) (B : Finset (Aux E)) (P : Test E) : Prop where
  blocks : ∀ Y, P.blocks Y ↔ Y ∈ K.blocks
  threshold : P.p = K.p
  room : (B.image pivot).card + P.limit ≤ K.countCap
  space : 2*P.limit ≤ K.degreeCap

def qualified (K : Geometry E V) (B : Finset (Aux E)) (t : Tree E)
    (m : ℕ) (L : Finset ℕ) :=
  t.nodes.filter fun r => r ≠ 0 ∧ ¬ t.Below r m ∧
    (∀ i ∈ t.nodes, t.Below r i → i ∉ L) ∧ cool K B (t.link r)

def make (K : Geometry E V) (B : Finset (Aux E)) (P : Test E)
    (U : Finset E) (t : Tree E) (m : ℕ) (L : Finset ℕ) : Marking E :=
  let I := qualified K B t m L
  ⟨t,m,P,L,I.image t.link,
    fun v => ∑ r ∈ I, if t.link r = v then (available K P t U r).card else 0⟩

omit [Fintype E] in
theorem legal_make {t : Tree E} {m : ℕ} {L : Finset ℕ}
    (fit : Fits K B P) (o : t.Occurs P w U W) (mark : t.Marked m W) :
    (make K B P U t m L).Legal K U W B := by
  let I := qualified K B t m L
  refine ⟨?_,mark,?_,fun _ hy => (fit.blocks _).mpr hy,fit.threshold,fit.room,fit.space,?_⟩
  · exact biUnion_subset.mpr (fun _ h => (o.valid _ h).2)
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,_⟩ := mem_filter.mp hr
    exact (o.valid _ a).2 (mem_sdiff.mp (o.entry _ a b).1).1
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,c,d,e⟩ := mem_filter.mp hr
    refine ⟨r,a,b,rfl,c,d,e,?_⟩
    change (∑ i ∈ I, if t.link i = t.link r then (available K P t U i).card else 0) = _
    rw [sum_eq_single_of_mem r hr,if_pos rfl]
    · rfl
    intro j hj ne
    obtain ⟨j1,j2,_⟩ := mem_filter.mp hj
    exact if_neg (fun he => ne (o.links _ j1 j2 _ a b he))

/-- A table may share one marked embedding across many comparison patterns.
All its charged links are specified by 'qualified'. -/
def Represents (K : Geometry E V) (B : Finset (Aux E)) (P : Test E)
    (U W : Finset E) (d : Marking E) :=
  ∃ w t m, t.Selected P w U W ∧ t.Marked m W ∧
    d = make K B P U t m (t.tagged w P.tag)

def chosen (d : Marking E) (U W : Finset E) (w : Data E) :=
  d.tree.Selected d.test w U W ∧ d.tree.tagged w d.test.tag = d.tagged

theorem finite_for_test (K : Geometry E V) (B : Finset (Aux E)) (P : Test E) (U W : Finset E) :
    ∃ D : Finset (Marking E), (∀ d ∈ D, Represents K B P U W d) ∧
      ∀ w, (∃ t : Tree E, t.Occurs P w U W) → ∃ d ∈ D, d.chosen U W w := by
  let A := {a : View E | ∃ w, P.view w = a ∧ ∃ t : Tree E, t.Occurs P w U W}
  have build (a : A) : ∃ d, Represents K B P U W d ∧ ∀ z, P.view z = a.val → d.chosen U W z := by
    obtain ⟨w,h,occ⟩ := a.property
    obtain ⟨t,sel⟩ := Tree.select occ
    obtain ⟨m,mark⟩ := sel.1.exists_mark
    exact ⟨make K B P U t m (t.tagged w P.tag),⟨w,t,m,sel,mark,rfl⟩,fun z hz =>
      ⟨sel.view (h.trans hz.symm),t.view_tag (hz.trans h.symm)⟩⟩
  choose d hd using build
  letI : Fintype A := Fintype.ofFinite A
  refine ⟨univ.image d,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact (hd a).1
  · intro w hw
    let a : A := ⟨P.view w,w,rfl,hw⟩
    exact ⟨d a,mem_image_of_mem _ (mem_univ a),(hd a).2 w rfl⟩

end Aux.Marking
end
end Round2
