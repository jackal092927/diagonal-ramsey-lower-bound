module

public import Round2.Support

@[expose] public section

namespace Round2.Rule
open Finset

variable {E : Type} {P : Finset E → Prop} {n m : ℕ}
  {X Y Z : Finset E} {x y v z : E}

theorem Walk.positive (p : Walk P n X Y x y) : 0 < n := by
  cases p <;> omega

theorem Walk.append (p : Walk P n X Y x y) (q : Walk P m Y Z v z) (diff : y ≠ v) :
    Walk P (n+m) X Z x z := by
  induction q with
  | one _ c d l r => exact .snoc p c d diff l r
  | snoc _ c d t l r ih => exact .snoc (ih p diff) c d t l r

theorem Walk.reverse (p : Walk P n X Y x y) : Walk P n Y X y x := by
  induction p with
  | one a b d l r => exact .one b a d.symm r l
  | @snoc n X Y Z x y z q c d t l r ih =>
    have b : P Y := by cases q with
                       | one _ h => exact h
                       | snoc _ h => exact h
    rw [Nat.add_comm]
    exact (Walk.one c b d.symm r l).append ih t.symm

variable {K : Rule E} {U : Finset E} {w : Data E}
  {b : Bool} {T : Multiset ℕ}

theorem Record.danger (r : K.Record U w X b T) : K.danger w X b := by
  cases r with
  | node _ _ I _ _ _ _ ho _ _ _ he =>
    intro e h hi
    by_contra hne
    exact hi.not_ge (he e (ho.symm ▸ mem_filter.mpr ⟨h,hne⟩)).2.2.1

def Scarce (K : Rule E) (U : Finset E) (w : Data E) :=
  ∀ X ∈ K.blocks, X ⊆ U → ∀ b, K.danger w X b → (K.free w X).card < K.f

theorem Scarce.unique (h : K.Scarce U w) (hm : ∀ A ∈ K.blocks, K.f ≤ A.card)
    (hx : X ∈ K.blocks) (hu : X ⊆ U) {c : Bool} (p : K.danger w X b)
    (q : K.danger w X c) : b = c := by
  by_contra ne
  have hf : X ⊆ K.free w X := by
    intro e he
    exact mem_filter.mpr ⟨he,le_of_not_gt fun g => ne ((p e he g).symm.trans (q e he g))⟩
  exact (h _ hx hu _ p).not_ge ((hm _ hx).trans (card_le_card hf))

theorem Clear.cross (cl : K.Clear U w)
    (p : Walk (K.dangerous U w) n X Y x y)
    (q : Walk (K.dangerous U w) m X Z v z)
    (a : n ≤ K.M) (b : m ≤ K.M) (diff : x ≠ v) :
    Y ≠ Z ∧ Disjoint Y Z := by
  obtain ⟨ne,h⟩ := cl (p.reverse.append q diff) (by omega)
  refine ⟨ne,disjoint_left.mpr fun e h1 h2 => ?_⟩
  have := (h e h1 h2).1
  have := p.positive
  have := q.positive
  omega

end Round2.Rule
