module

public import Round2.Unroll
public import Round2.Headroom

@[expose] public section

namespace Round2
open Finset
noncomputable section

namespace Rule
variable {E : Type} [DecidableEq E] {K : Rule E} {U X W : Finset E}
  {w : Data E} {b : Bool} {T : Multiset ℕ} {t : Tree E}

namespace Trace
variable (r : K.Trace U w X b T t)
include r

theorem links (i) (hi : i ∈ t.nodes) (ni : i ≠ 0) (j) (hj : j ∈ t.nodes)
    (nj : j ≠ 0) (eq : t.link i = t.link j) : i = j := by
  by_contra ne
  have a := r.entry _ hi ni
  have c := r.entry _ hj nj
  have paint : t.color i = t.color j :=
    a.2.1.symm.trans ((congrArg w.color eq).trans c.2.1)
  rcases (r.between _ hi _ hj ne).2 _ a.1 (eq.symm ▸ c.1) with
    ⟨_,hp,_⟩ | ⟨_,hp,_⟩
  · exact (r.parent _ hi ni).2.2.2 (hp.symm ▸ paint.symm)
  · exact (r.parent _ hj nj).2.2.2 (hp.symm ▸ paint)

theorem support : t.support ⊆ U :=
  biUnion_subset.mpr fun _ hi => (r.valid _ hi).2.1

theorem full (minimal : w ∈ K.minimal U)
    (bad : ∀ V, K.Record V w X b T → ¬ K.Safe V w) : t.support = U := by
  by_contra ne
  exact bad _ (r.recover _ (Subset.refl _))
    (minimal.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨r.support,ne⟩)).1

theorem occurs {P : Test E} (bl : ∀ A ∈ K.blocks, P.blocks A) (ar : P.arity = K.f)
    (p : P.p = K.p) (lim : T.card+1 ≤ P.limit) (tags : P.need ≤ T.count P.tag)
    (st : P.terminal → K.Stop w X b) (hit : ∃ v, t.support ∩ W = {v}) :
    t.Occurs P w U W := by
  refine ⟨r.root,r.size.trans_le lim,?_,?_,r.parent,r.links,?_,?_,?_,?_,?_,?_,hit⟩
  · intro i hi
    have h := r.valid _ hi
    exact ⟨bl _ h.1,h.2.1⟩
  · rw [ar]
    exact r.arity
  · exact fun _ hi _ hj eq => by_contra fun ne => (r.between _ hi _ hj ne).1 eq
  · exact fun _ hi _ hj ne => (r.between _ hi _ hj ne).2
  · exact fun _ hi v hv => ((r.groups _ hi v).mp hv).2
  · intro i hi hn
    obtain ⟨a,c,d,e⟩ := r.entry i hi hn
    rw [p]
    refine ⟨(r.groups _ hi _).mpr ⟨a,c⟩,d,?_⟩
    intro v hv
    have g := (r.groups _ hi _).mp hv
    exact e v g.1 g.2
  · intro h v hv
    have g := (r.groups _ r.root v).mp hv
    rw [r.base,r.paint] at g
    rw [p]
    exact st h v g.1 g.2
  · rw [r.tags]
    exact tags

end Trace

/-- A stopped unrolling either passes the single-hit test or meets W in
at least two distinct variables. In the latter case it is still a separated
tree on the entire support, witnessed by a singleton exposure. -/
def MultiTree (J : Finset (Test E)) (U W : Finset E) (w : Data E) :=
  2 ≤ (U ∩ W).card ∧ ∃ P ∈ J, ∃ v ∈ U ∩ W, ∃ t : Tree E, t.support = U ∧ t.Occurs P w U {v}

theorem Trace.multiple {J : Finset (Test E)} {P : Test E} (r : K.Trace U w X b T t)
    (ex : w ∈ K.exceptional J U W) (touch : ¬Disjoint U W) (mem : P ∈ J)
    (bl : ∀ A ∈ K.blocks, P.blocks A) (ar : P.arity = K.f) (p : P.p = K.p)
    (lim : T.card+1 ≤ P.limit) (tags : P.need ≤ T.count P.tag) (st : P.terminal → K.Stop w X b)
    (bad : ∀ V, K.Record V w X b T → ¬ K.Safe V w) : MultiTree J U W w := by
  have full := r.full ex.1 bad
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp touch
  have hvw := mem_inter.mpr ⟨hv,hv'⟩
  have pos : 0 < (U ∩ W).card := card_pos.mpr ⟨v,hvw⟩
  have ne : (U ∩ W).card ≠ 1 := by
    intro h
    apply ex.2
    refine ⟨P,mem,t,r.occurs bl ar p lim tags st ?_⟩
    rw [full]
    exact card_eq_one.mp h
  refine ⟨by omega,P,mem,v,hvw,t,full,r.occurs bl ar p lim tags st ⟨v,?_⟩⟩
  rw [full,inter_eq_right.mpr (singleton_subset_iff.mpr hv)]

end Rule
end
end Round2
