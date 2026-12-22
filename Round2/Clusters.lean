module

public import Round2.WalkSupport
public import Round2.TraceCases

@[expose] public section

namespace Round2
open Finset
noncomputable section
variable {E : Type} [DecidableEq E] {S U W : Finset E} {w : Data E}
  {P : Test E} {t : Tree E} {K : Rule E} {m : ℕ}

namespace Tree
def family (t : Tree E) := t.nodes.image t.block

theorem family_span (t : Tree E) : Rule.spanSet t.family = t.support := by
  ext e
  simp [Rule.spanSet,family,support]

namespace Occurs
variable (o : t.Occurs P w U W)
include o

theorem family_joined : Rule.Joined t.family := by
  intro R step
  have inF (i) (hi : i ∈ t.nodes) : t.block i ∈ t.family := mem_image_of_mem _ hi
  have base (i) (hi : i ∈ t.nodes) : R (t.block i) ↔ R (t.block 0) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i = 0
      · rw [z]
      obtain ⟨hp,lt,link,_⟩ := o.parent i hi z
      have h : ¬Disjoint (t.block i) (t.block (t.parent i)) := not_disjoint_iff.mpr
        ⟨_,(mem_sdiff.mp (o.entry _ hi z).1).1,link⟩
      refine Iff.trans ?_ (ih _ lt hp)
      exact ⟨step _ (inF _ hi) _ (inF _ hp) h,
        step _ (inF _ hp) _ (inF _ hi) (fun d => h d.symm)⟩
  intro X hx Y hy h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact (base j hj).mpr ((base i hi).mp h)

theorem family_danger (bl : ∀ F, P.blocks F → F ∈ K.blocks) (cut : P.p = K.p) :
    ∀ F ∈ t.family, K.dangerous U w F := by
  intro F h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine ⟨bl _ (o.valid _ hi).1,(o.valid _ hi).2,t.color i,?_⟩
  intro v hv high
  apply o.mono i hi
  refine mem_sdiff.mpr ⟨hv,?_⟩
  intro bad
  obtain ⟨j,hj,rfl⟩ := mem_image.mp bad
  obtain ⟨a,b,_⟩ := mem_filter.mp hj
  exact high.not_ge (cut ▸ (o.entry _ a b).2.1)

end Occurs
end Tree

namespace Rule

def LinearBlocks (A : Finset (Finset E)) :=
  ∀ F ∈ A, ∀ G ∈ A, F ≠ G → (F ∩ G).card ≤ 1

def PairCase (K : Rule E) (S : Finset E) (w : Data E) :=
  ∃ F G, K.dangerous S w F ∧ K.dangerous S w G ∧ F ≠ G ∧
    2 ≤ (F ∩ G).card ∧ F ∪ G = S

/-- The union of a pair with a two-variable intersection is already bad.
Minimality prevents paying for arbitrary extra blocks around that pair. -/
theorem minimal_pair (bad : w ∈ K.minimal S) {F G : Finset E}
    (f : K.dangerous S w F) (g : K.dangerous S w G) (ne : F ≠ G)
    (multi : 2 ≤ (F ∩ G).card) : F ∪ G = S := by
  by_contra eq
  have sub := union_subset f.2.1 g.2.1
  have cl := (bad.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)).2
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp multi
  have a : K.dangerous (F ∪ G) w F := ⟨f.1,subset_union_left,f.2.2⟩
  have b : K.dangerous (F ∪ G) w G := ⟨g.1,subset_union_right,g.2.2⟩
  have h := cl (.one a b ne (mem_inter.mp hx).1 (mem_inter.mp hx).2) (by omega)
  exact d (h.2 y (mem_inter.mp hy).1 (mem_inter.mp hy).2).2.symm

def Cluster (K : Rule E) (m : ℕ) (S W : Finset E) (w : Data E) :=
  ∃ A : Finset (Finset E), A.Nonempty ∧ Joined A ∧ LinearBlocks A ∧
    (∀ F ∈ A, K.dangerous S w F) ∧ A.card ≤ K.H + 2*K.M + 2 ∧ spanSet A = S ∧
    (S.card ≤ A.card*(m-1) ∨ 2 ≤ (S ∩ W).card)

theorem cluster_or_pair (bad : w ∈ K.minimal S) {A : Finset (Finset E)}
    (ne : A.Nonempty) (j : Joined A) (danger : ∀ F ∈ A, K.dangerous S w F)
    (size : A.card ≤ K.H + 2*K.M + 2) (full : spanSet A = S)
    (witness : S.card ≤ A.card*(m-1) ∨ 2 ≤ (S ∩ W).card) :
    K.PairCase S w ∨ K.Cluster m S W w := by
  by_cases lin : LinearBlocks A
  · exact Or.inr ⟨A,ne,j,lin,danger,size,full,witness⟩
  unfold LinearBlocks at lin
  push Not at lin
  obtain ⟨F,hf,G,hg,d,le⟩ := lin
  exact Or.inl ⟨F,G,danger _ hf,danger _ hg,d,le,minimal_pair bad (danger _ hf) (danger _ hg) d le⟩

def Obstruction (K : Rule E) (m : ℕ) (S W : Finset E) (w : Data E) :=
  K.Many S w ∨ K.PairCase S w ∨ K.Cluster m S W w

end Rule
namespace Params

theorem obstruction {u : Params} {S W : Finset u.E} {w : Data u.E}
    (b : u.Numeric) (hf : u.f ≤ u.s.m) (ex : w ∈ u.tests.exceptional u.allTests S W)
    (touch : ¬Disjoint S W) (labels : ∀ e ∈ S, w.tag e ∈ u.tests.alphabet)
    (strict : Set.InjOn w.weight ↑S) : u.tests.Obstruction u.s.m S W w := by
  rcases exceptional_cases b hf ex touch labels strict with h | h | h
  · exact Or.inl h
  · obtain ⟨A,ne,j,danger,size,full,hi⟩ :=
      Rule.minimal_cycle ex.1 h (m := u.s.m) (fun _ h => (u.counts b).uniform _ h)
    exact Or.inr (Rule.cluster_or_pair ex.1 ne j danger (by omega) full (.inl hi))
  obtain ⟨hits,P,hp,v,_,t,full,o⟩ := h
  have data : (∀ F, P.blocks F → F ∈ u.tests.blocks) ∧ P.p = u.tests.p ∧
      P.limit ≤ u.tests.H := by
    classical
    rcases mem_insert.mp hp with rfl | mem
    · exact ⟨fun _ h => h,rfl,min_le_right _ _⟩
    obtain ⟨_,_,rfl⟩ := mem_image.mp mem
    exact ⟨fun _ h => h,rfl,le_rfl⟩
  refine Or.inr (Rule.cluster_or_pair ex.1 (A := t.family)
    ⟨_,mem_image_of_mem _ o.root⟩ o.family_joined (o.family_danger data.1 data.2.1)
    ?_ (t.family_span.trans full) (.inr hits))
  exact card_image_le.trans ((o.size.trans data.2.2).trans (by omega))

end Params
end
end Round2
