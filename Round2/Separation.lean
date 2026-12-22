module

public import Round2.GraftCount

@[expose] public section

namespace Round2.Rule
open Finset Tree
noncomputable section
variable {E : Type}

def Between (t : Tree E) (i j : ℕ) :=
  t.block i ≠ t.block j ∧ ∀ v ∈ t.block i, v ∈ t.block j →
    (i ≠ 0 ∧ t.parent i = j ∧ t.link i = v) ∨ (j ≠ 0 ∧ t.parent j = i ∧ t.link j = v)

theorem Between.swap {t : Tree E} {i j : ℕ} (h : Between t i j) : Between t j i :=
  ⟨h.1.symm,fun x a b => (h.2 x b a).symm⟩

variable [DecidableEq E]

/-- Data maintained during induction on a raw record. In particular the
record can be reconstructed on its tree support and each non-root node is
reached by a path with an initially opposite first link. -/
structure Trace (K : Rule E) (U : Finset E) (w : Data E) (X : Finset E)
    (b : Bool) (T : Multiset ℕ) (t : Tree E) : Prop where
  root : 0 ∈ t.nodes
  base : t.block 0 = X
  paint : t.color 0 = b
  size : t.nodes.card = T.card+1
  tags : ∀ j, (t.tagged w j).card = T.count j
  valid : ∀ i ∈ t.nodes, t.block i ∈ K.blocks ∧ t.block i ⊆ U ∧ K.danger w (t.block i) (t.color i)
  arity : ∀ i ∈ t.nodes, (t.children i).card < K.f
  groups : ∀ i ∈ t.nodes, ∀ v, v ∈ t.group i ↔ v ∈ t.block i ∧ w.color v = t.color i
  parent : ∀ i ∈ t.nodes, i ≠ 0 → t.parent i ∈ t.nodes ∧ t.parent i < i ∧
    t.link i ∈ t.block (t.parent i) ∧ t.color (t.parent i) ≠ t.color i
  entry : ∀ i ∈ t.nodes, i ≠ 0 → K.Entry w (t.block i) (t.color i) (t.link i)
  between : ∀ i ∈ t.nodes, ∀ j ∈ t.nodes, i ≠ j → Between t i j
  route : ∀ i ∈ t.nodes, i ≠ 0 → ∃ n x y, n ≤ T.card ∧ w.color x ≠ b ∧
    Walk (K.dangerous U w) n X (t.block i) x y
  recover : ∀ V, t.support ⊆ V → K.Record V w X b T

structure Fan (K : Rule E) (U : Finset E) (w : Data E) (X : Finset E) (b : Bool)
    (I : Finset E) (Y : E → Finset E) (D : E → Multiset ℕ) (a : E → Tree E) : Prop where
  wide : ∀ A ∈ K.blocks, K.f ≤ A.card
  scarce : K.Scarce U w
  clear : K.Clear U w
  valid : X ∈ K.blocks
  inside : X ⊆ U
  opp : I = opposite w X b
  arity : I.card < K.f
  short : ∀ e ∈ I, (D e).card+1 ≤ K.M
  entry : ∀ e ∈ I, K.Entry w (Y e) (!b) e
  traces : ∀ e ∈ I, K.Trace U w (Y e) (!b) (D e) (a e)

namespace Fan
variable {K : Rule E} {U X I : Finset E} {w : Data E} {b : Bool}
    {Y : E → Finset E} {D : E → Multiset ℕ} {a : E → Tree E}
    {e f : E} {i j : ℕ} (h : K.Fan U w X b I Y D a)
include h

theorem contrary (he : e ∈ I) : e ∈ X ∧ w.color e ≠ b :=
  mem_filter.mp (h.opp ▸ he : e ∈ opposite w X b)

theorem danger : K.danger w X b := by
  intro e he hgt
  by_contra hc
  have m : e ∈ I := h.opp.symm ▸ (mem_filter.mpr ⟨he,hc⟩ : e ∈ opposite w X b)
  exact hgt.not_ge (h.entry e m).2.2.1

theorem edge (he : e ∈ I) : Walk (K.dangerous U w) 1 X (Y e) e e := by
  have r := h.traces _ he
  have v := r.valid 0 r.root
  rw [r.base,r.paint] at v
  have ne : X ≠ Y e := by
    intro eq
    have hn := h.scarce.unique h.wide h.valid h.inside h.danger (eq.symm ▸ v.2.2 :
      K.danger w X (!b))
    cases b <;> contradiction
  exact .one ⟨h.valid,h.inside,b,h.danger⟩ ⟨v.1,v.2.1,_,v.2.2⟩ ne
    (h.contrary he).1 (h.entry _ he).1

theorem reach (he : e ∈ I) (hi : i ∈ (a e).nodes) :
    ∃ n y, n ≤ (D e).card+1 ∧ Walk (K.dangerous U w) n X ((a e).block i) e y ∧
      (n = 1 → i = 0) := by
  have r := h.traces _ he
  by_cases hn : i = 0
  · subst i
    rw [r.base]
    exact ⟨1,e,by omega,h.edge he,fun _ => rfl⟩
  obtain ⟨m,x,y,hm,hx,p⟩ := r.route _ hi hn
  have ne : e ≠ x := fun eq => hx (eq ▸ (h.entry _ he).2.1)
  exact ⟨1+m,y,by omega,(h.edge he).append p ne,fun ha => by have := p.positive; omega⟩

variable [Fintype E] [Nonempty E]

theorem root_between (he : e ∈ I) (hi : i ∈ (a e).nodes) :
    Between (graft X b I a) 0 (slot e i) := by
  obtain ⟨n,y,le,p,eq⟩ := h.reach he hi
  obtain ⟨ne,m⟩ := h.clear p ((le.trans (h.short _ he)).trans (by omega))
  rw [Between,graft_base,graft_block]
  refine ⟨ne,fun v hx hv => Or.inr ⟨slot_ne _ _,?_⟩⟩
  obtain ⟨hn,hv⟩ := m _ hx hv
  simp [eq hn,hv]

theorem distinct_branches (he : e ∈ I) (hi : i ∈ (a e).nodes)
    (hf : f ∈ I) (hj : j ∈ (a f).nodes) (ne : e ≠ f) :
    Between (graft X b I a) (slot e i) (slot f j) := by
  obtain ⟨_,_,n,p,_⟩ := h.reach he hi
  obtain ⟨_,_,m,q,_⟩ := h.reach hf hj
  obtain ⟨diff,dis⟩ := h.clear.cross p q (n.trans (h.short _ he)) (m.trans (h.short _ hf)) ne
  rw [Between,graft_block,graft_block]
  exact ⟨diff,fun _ u v => (disjoint_left.mp dis u v).elim⟩

theorem between (hi : i ∈ (graft X b I a).nodes) (hj : j ∈ (graft X b I a).nodes)
    (ne : i ≠ j) : Between (graft X b I a) i j := by
  rcases graft_cases hi with rfl | ⟨e,he,i,ai,rfl⟩ <;>
    rcases graft_cases hj with rfl | ⟨f,hf,j,aj,rfl⟩
  · exact (ne rfl).elim
  · exact h.root_between hf aj
  · exact (h.root_between he ai).swap
  by_cases eq : e = f
  · subst f
    have v := (h.traces _ he).between i ai j aj (fun h => ne (congrArg (slot e) h))
    rw [Between,graft_block,graft_block]
    refine ⟨v.1,fun x hx hy => ?_⟩
    rcases v.2 x hx hy with ⟨a₁,a₂,a₃⟩ | ⟨a₁,a₂,a₃⟩
    · exact Or.inl ⟨slot_ne _ _,by simp [a₁,a₂,a₃]⟩
    · exact Or.inr ⟨slot_ne _ _,by simp [a₁,a₂,a₃]⟩
  exact h.distinct_branches he ai hf aj eq

end Fan
end
end Round2.Rule
