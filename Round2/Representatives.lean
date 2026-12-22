module

public import Round2.Enumeration
public import Round2.NodeFactors

@[expose] public section

/-! One representative per collection of active group tests, test type and
minimization scores. Arbitrary node names and inactive fields have no cost. -/
namespace Round2.Aux
open Finset
open scoped Classical
noncomputable section
variable {E V : Type} [DecidableEq E] {K : Geometry E V} {U W : Finset E}
  {B : Finset (Aux E)} {J : Finset (Test E)} {w z : Data E}
namespace Marking

def key (d : Marking E) :=
  (d.test,d.tree.nodes.card,d.tree.cost d.test,d.tree.nodes.image d.accepts)

variable {d e : Marking E}

theorem accept_all (h : d.chosen U W w) :
    ∀ i ∈ d.tree.nodes, w ∈ d.accepts i := by
  obtain ⟨⟨o,_⟩,mask⟩ := h
  intro i hi
  refine ⟨o.mono i hi,?_,?_⟩
  · intro hn
    obtain ⟨_,h1,h2⟩ := o.entry _ hi hn
    refine ⟨h1,h2,?_⟩
    rw [←mask, Tree.tagged, mem_filter]
    exact ⟨fun a => ⟨hi,hn,a⟩,fun a => a.2.2⟩
  · rintro rfl
    exact o.stop

theorem restore (hz : d.chosen U W z) (h : ∀ i ∈ d.tree.nodes, w ∈ d.accepts i) :
    d.tree.Occurs d.test w U W ∧ d.tree.tagged w d.test.tag = d.tagged := by
  obtain ⟨⟨o,_⟩,mask⟩ := hz
  have tags : d.tree.tagged w d.test.tag = d.tagged := by
    ext i
    rw [Tree.tagged,mem_filter]
    constructor
    · exact fun a => ((h _ a.1).2.1 a.2.1).2.2.mp a.2.2
    · intro a
      have b : i ∈ d.tree.tagged z d.test.tag := mask.symm ▸ a
      obtain ⟨c,n,_⟩ := mem_filter.mp b
      exact ⟨c,n,((h _ c).2.1 n).2.2.mpr a⟩
  refine ⟨⟨o.root,o.size,o.valid,o.arity,o.parent,o.links,o.distinct,o.meet,
    fun _ hi => (h _ hi).1,?_,(h _ o.root).2.2 rfl,?_,o.one⟩,tags⟩
  · intro i hi hn
    exact ⟨(o.entry _ hi hn).1,((h _ hi).2.1 hn).1,((h _ hi).2.1 hn).2.1⟩
  · rw [tags,←mask]
    exact o.hits

theorem switch_key (eq : d.key = e.key) (hd : d.chosen U W w) (he : e.chosen U W z) :
    e.chosen U W w := by
  simp only [key,Prod.mk.injEq] at eq
  obtain ⟨a,b,c,f⟩ := eq
  have hc (i) (hi : i ∈ e.tree.nodes) : w ∈ e.accepts i := by
    have h : e.accepts i ∈ d.tree.nodes.image d.accepts :=
      f.symm ▸ mem_image_of_mem _ hi
    obtain ⟨j,hj,x⟩ := mem_image.mp h
    rw [← x]
    exact accept_all hd j hj
  obtain ⟨o,mask⟩ := restore he hc
  refine ⟨⟨o,?_⟩,mask⟩
  intro t ot lt
  apply hd.1.2 t (a.symm ▸ ot)
  unfold Tree.Earlier at lt ⊢
  rw [b,c,a]
  exact lt

end Marking


theorem Table.realized (D : Table K B J U W) {d} (h : d ∈ D.trees) :
    ∃ w, d.chosen U W w := by
  obtain ⟨P,_,v,t,m,sel,_,rfl⟩ := D.real d h
  exact ⟨v,sel,rfl⟩

theorem Table.reduce (D : Table K B J U W) :
    ∃ D' : Table K B J U W, D'.trees ⊆ D.trees ∧ Set.InjOn (Marking.key (E := E)) ↑D'.trees := by
  let A := D.trees.image Marking.key
  have reps (a : ↥A) : ∃ d ∈ D.trees, d.key = a.val := mem_image.mp a.property
  choose r hr using reps
  let T := univ.image r
  have sub : T ⊆ D.trees := by
    intro d hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact (hr a).1
  have full : ∀ w ∈ Rule.matchesAny J U W, ∃ d ∈ T, d.chosen U W w := by
    intro w hw
    obtain ⟨d,hd,sel⟩ := D.full w hw
    let a : ↥A := ⟨d.key,mem_image_of_mem _ hd⟩
    obtain ⟨z,hz⟩ := D.realized (hr a).1
    exact ⟨r a,mem_image_of_mem _ (mem_univ a),Marking.switch_key (hr a).2.symm sel hz⟩
  refine ⟨⟨T,fun _ h => D.real _ (sub h),full⟩,sub,?_⟩
  intro d hd e he eq
  obtain ⟨a,_,rfl⟩ := mem_image.mp (show d ∈ T from hd)
  obtain ⟨b,_,rfl⟩ := mem_image.mp (show e ∈ T from he)
  exact congrArg r (Subtype.ext ((hr a).2.symm.trans (eq.trans (hr b).2)))

variable [Fintype E]

theorem reduced_table (K : Geometry E V) (B : Finset (Aux E)) (J : Finset (Test E))
    (U W : Finset E) :
    ∃ D : Table K B J U W, Set.InjOn (Marking.key (E := E)) ↑D.trees := by
  obtain ⟨D⟩ := table_exists K B J U W
  obtain ⟨D',_,inj⟩ := D.reduce
  exact ⟨D',inj⟩

end
end Round2.Aux
