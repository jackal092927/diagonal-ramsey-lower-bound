module

public import Round2.Connected

@[expose] public section

namespace Round2.Rule
open Finset
noncomputable section
variable {E : Type} [DecidableEq E] {K : Rule E} {U X Y Z : Finset E}
  {w : Data E} {x y z : E} {n m : ℕ} {A : Finset (Finset E)}

/-- If the excess is zero, every new block adds m-1 variables and the
current endpoint has only its last link in common with all earlier blocks. -/
structure WalkCover (K : Rule E) (U : Finset E) (w : Data E) (m n : ℕ) (X Y : Finset E)
    (x y : E) (A : Finset (Finset E)) : Prop where
  first : X ∈ A
  last : Y ∈ A
  joined : Joined A
  valid : ∀ F ∈ A, K.dangerous U w F
  count : A.card ≤ n+1
  replay : ∀ V, spanSet A ⊆ V → Walk (K.dangerous V w) n X Y x y
  tight : A.card * (m-1) < (spanSet A).card →
    X ≠ Y ∧ (∀ e ∈ X, e ∈ Y → n = 1 ∧ e = x) ∧
      ∀ F ∈ A, F ≠ Y → ∀ e ∈ F, e ∈ Y → e = y

theorem WalkCover.start (a : K.dangerous U w X) (b : K.dangerous U w Y)
    (diff : X ≠ Y) (l : x ∈ X) (r : x ∈ Y) (unif : ∀ F ∈ K.blocks, F.card = m) :
    K.WalkCover U w m 1 X Y x x (insert Y {X}) := by
  have sub : x ∈ spanSet {X} := sub_span (mem_singleton_self X) l
  have small : (spanSet {X}).card ≤ ({X} : Finset (Finset E)).card * (m-1)+1 := by
    simp [spanSet,unif _ a.1]
    omega
  have ne : Y ∉ ({X} : Finset (Finset E)) := fun h => diff (mem_singleton.mp h).symm
  have grow := add_size ne (unif _ b.1) sub r small
  have xmem : X ∈ insert Y {X} := mem_insert_of_mem (mem_singleton_self X)
  refine ⟨xmem,mem_insert_self _ _,(Joined.one X).add (mem_singleton_self X)
    (not_disjoint_iff.mpr ⟨x,l,r⟩),?_,by rw [card_insert_of_notMem ne,card_singleton],?_,?_⟩
  · intro F h
    rcases mem_insert.mp h with rfl | h
    · exact b
    · exact (mem_singleton.mp h).symm ▸ a
  · intro V sub
    exact .one ⟨a.1,(sub_span xmem).trans sub,a.2.2⟩
      ⟨b.1,(sub_span (mem_insert_self _ _)).trans sub,b.2.2⟩ diff l r
  · intro gt
    have eq := (grow.2 gt).2
    have f (e) (he : e ∈ X) (hy : e ∈ Y) : e = x :=
      mem_singleton.mp (eq ▸ mem_inter.mpr ⟨hy,sub_span (mem_singleton_self X) he⟩)
    refine ⟨diff,fun e he hy => ⟨rfl,f e he hy⟩,?_⟩
    intro F h hn e he hy
    have ex := mem_singleton.mp ((mem_insert.mp h).resolve_left hn)
    exact f _ (ex ▸ he) hy

theorem WalkCover.extend (q : K.WalkCover U w m n X Y x y A)
    (c : K.dangerous U w Z) (diff : Y ≠ Z) (turn : y ≠ z)
    (l : z ∈ Y) (r : z ∈ Z) (unif : ∀ F ∈ K.blocks, F.card = m) :
    K.WalkCover U w m (n+1) X Z x z (insert Z A) := by
  have prev : spanSet A ⊆ spanSet (insert Z A) := by rw [span_add]; exact subset_union_right
  refine ⟨mem_insert_of_mem q.first,mem_insert_self _ _,q.joined.add q.last
    (not_disjoint_iff.mpr ⟨z,l,r⟩),?_,?_,?_,?_⟩
  · intro F h
    rcases mem_insert.mp h with rfl | h
    · exact c
    · exact q.valid _ h
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right q.count 1)
  · intro V sub
    exact .snoc (q.replay V (prev.trans sub)) ⟨c.1,(sub_span (mem_insert_self _ _)).trans sub,
      c.2.2⟩ diff turn l r
  intro gt
  by_cases hz : Z ∈ A
  · rw [insert_eq_of_mem hz] at gt
    exact (turn ((q.tight gt).2.2 Z hz diff.symm z r l).symm).elim
  have le := span_bound q.joined (fun _ h => unif _ (q.valid _ h).1) ⟨_,q.first⟩
  obtain ⟨big,eq⟩ := (add_size hz (unif _ c.1) (sub_span q.last l) r le).2 gt
  have endpoint := q.tight big
  have uniq (F) (hf : F ∈ A) (e) (he : e ∈ F) (he' : e ∈ Z) : e = z :=
    mem_singleton.mp (eq ▸ mem_inter.mpr ⟨he',sub_span hf he⟩)
  refine ⟨fun h => hz (h ▸ q.first),?_,fun _ h ne => uniq _
    ((mem_insert.mp h).resolve_left ne)⟩
  intro e hx he
  have ez := uniq X q.first e hx he
  exact (turn (endpoint.2.2 X q.first endpoint.1 z (ez ▸ hx) l).symm).elim

theorem Walk.cover (p : Walk (K.dangerous U w) n X Y x y)
    (unif : ∀ F ∈ K.blocks, F.card = m) :
    ∃ A, K.WalkCover U w m n X Y x y A := by
  induction p with
  | one a b d l r => exact ⟨_,WalkCover.start a b d l r unif⟩
  | snoc _ c d t l r ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,h.extend c d t l r unif⟩

theorem minimal_cycle (h : w ∈ K.minimal U) (bad : ¬ K.Clear U w)
    (unif : ∀ F ∈ K.blocks, F.card = m) :
    ∃ A, A.Nonempty ∧ Joined A ∧ (∀ F ∈ A, K.dangerous U w F) ∧
      A.card ≤ 2*K.M+2 ∧ spanSet A = U ∧ U.card ≤ A.card*(m-1) := by
  unfold Clear at bad
  push Not at bad
  obtain ⟨n,X,Y,x,y,p,b,g⟩ := bad
  obtain ⟨A,q⟩ := p.cover unif
  have sub : spanSet A ⊆ U := biUnion_subset.mpr fun _ a => (q.valid _ a).2.1
  have all : spanSet A = U := by
    by_contra ne
    have s := (h.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).2
    have t := s (q.replay _ (Subset.refl _)) b
    obtain ⟨e,a,c,f⟩ := g t.1
    exact f (t.2 _ a c).1 (t.2 _ a c).2
  refine ⟨A,⟨_,q.first⟩,q.joined,q.valid,q.count.trans (by omega),all,?_⟩
  rw [← all]
  by_contra! lt
  obtain ⟨e,a,c,f⟩ := g (q.tight lt).1
  have m := (q.tight lt).2.1 e a c
  exact f m.1 m.2

end
end Round2.Rule
