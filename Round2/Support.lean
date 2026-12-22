module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Round2.Intrinsic
public import Mathlib.Tactic.Choose
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Round2.Rule
open Finset
noncomputable section
variable {E : Type} [DecidableEq E] {K : Rule E}
  {U X Y : Finset E} {w : Data E} {m n : ℕ} {x y : E}
  {b : Bool} {T : Multiset ℕ}

/-- A repeated variable in the unrolled explanation is counted with its
multiplicity in the upper bound. -/
theorem Record.small (r : K.Record U w X b T) (unif : ∀ A ∈ K.blocks, A.card = m) :
    ∃ S ⊆ U, S.card ≤ (T.card+1)*m ∧ ∀ V, S ⊆ V → K.Record V w X b T := by
  induction r with
  | node X b I Y D hv hx ho ha _ hs he ih =>
    choose! A hA using ih
    let S := I.biUnion A
    have su : S ⊆ U := biUnion_subset.mpr (fun i h => (hA i h).1)
    refine ⟨S ∪ X,union_subset su hx,?_,?_⟩
    · rw [Multiset.card_sum, add_mul, one_mul, Finset.sum_mul]
      refine (card_union_le _ _).trans (Nat.add_le_add
        (card_biUnion_le.trans (sum_le_sum fun e h => ?_)) (unif _ hv).le)
      rw [Multiset.card_cons]
      exact (hA e h).2.1
    · intro V sub
      obtain ⟨a,c⟩ := union_subset_iff.mp sub
      exact .node X b I Y D hv c ho ha
        (fun e h => (hA e h).2.2 _ ((subset_biUnion_of_mem A h).trans a)) hs he

theorem Walk.small (p : Walk (K.dangerous U w) n X Y x y)
    (unif : ∀ A ∈ K.blocks, A.card = m) :
    ∃ S ⊆ U, S.card ≤ (n+1)*m ∧ ∀ V, S ⊆ V → Walk (K.dangerous V w) n X Y x y := by
  induction p with
  | @one X Y x a b d l r =>
    refine ⟨X ∪ Y,union_subset a.2.1 b.2.1,?_,?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [unif _ a.1, unif _ b.1, add_mul, one_mul]
    · intro V sub
      obtain ⟨s,t⟩ := union_subset_iff.mp sub
      exact .one ⟨a.1,s,a.2.2⟩ ⟨b.1,t,b.2.2⟩ d l r
  | @snoc n X Y Z x y z _ c d t l r ih =>
    obtain ⟨S,s,h,go⟩ := ih
    refine ⟨S ∪ Z,union_subset s c.2.1,?_,?_⟩
    · rw [add_mul (n+1) 1, one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add h (unif Z c.1).le)
    · intro V sub
      obtain ⟨a,b⟩ := union_subset_iff.mp sub
      exact .snoc (go _ a) ⟨c.1,b,c.2.2⟩ d t l r

def maxSupport (K : Rule E) (m : ℕ) := 2 + (K.H + 2*K.M+2)*m

theorem failure_small (h : w ∉ K.intrinsic U) (unif : ∀ A ∈ K.blocks, A.card = m) :
    ∃ S ⊆ U, S.card ≤ K.maxSupport m ∧ w ∉ K.intrinsic S := by
  by_contra! good
  have ht : ∀ A ∈ K.blocks, A ⊆ U → w ∈ K.intrinsic A := by
    intro A ha sub
    refine good A sub ?_
    rw [maxSupport, unif _ ha]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)
  have hr : ∀ X b T, K.Record U w X b T →
      ∃ S, w ∈ K.intrinsic S ∧ K.Record S w X b T := by
    intro X b T r
    obtain ⟨S,hS,hs,f⟩ := r.small unif
    have hh := r.bounded
    exact ⟨S,good S hS (hs.trans ((Nat.mul_le_mul_right _ (show T.card+1 ≤ K.H+2*K.M+2
      by omega)).trans (Nat.le_add_left _ _))), f _ (Subset.refl _)⟩
  apply h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro e he
    have g := good {e} (singleton_subset_iff.mpr he) (by rw [card_singleton,maxSupport]; omega)
    exact g.1.labels_ok _ (mem_singleton_self _)
  · intro e he f hf eq
    have g := good {e,f} (insert_subset he (singleton_subset_iff.mpr hf))
      ((card_le_two).trans (Nat.le_add_right _ _))
    exact g.1.strict (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) eq
  · exact fun A ha sub => (ht A ha sub).1.scarce _ ha (Subset.refl _)
  · intro A b T r
    obtain ⟨S,g,s⟩ := hr _ _ _ r
    exact g.1.no_repeat _ _ _ s
  · intro A b T r
    obtain ⟨S,g,s⟩ := hr _ _ _ r
    exact g.1.no_stop _ _ _ s
  · intro l X Y x y p hl
    obtain ⟨S,s,hs,f⟩ := p.small unif
    have b : l+1 ≤ K.H+2*K.M+2 := by omega
    have g := good S s (hs.trans ((Nat.mul_le_mul_right _ b).trans (Nat.le_add_left _ _)))
    exact g.2 (f _ (Subset.refl _)) hl

def minimal (K : Rule E) (S : Finset E) :=
  {w | w ∉ K.intrinsic S ∧ ∀ T ⊂ S, w ∈ K.intrinsic T}

theorem failure_minimal {W : Finset E} (h : w ∉ K.intrinsic U)
    (g : w ∈ K.intrinsic (U \ W)) (unif : ∀ A ∈ K.blocks, A.card = m) :
    ∃ S ⊆ U, S.card ≤ K.maxSupport m ∧ ¬Disjoint S W ∧ w ∈ K.minimal S := by
  classical
  obtain ⟨A,hu,hb,ha⟩ := failure_small h unif
  let F := A.powerset.filter fun S => w ∉ K.intrinsic S
  have hn : F.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ha⟩⟩
  obtain ⟨S,hS,min⟩ := exists_min_image F Finset.card hn
  obtain ⟨s,b⟩ := mem_filter.mp hS
  have i := mem_powerset.mp s
  have su := i.trans hu
  refine ⟨S,su,(card_le_card i).trans hb,fun hd => b (hereditary (subset_sdiff.mpr
    ⟨su,hd⟩) g),b,?_⟩
  intro T hT
  by_contra nt
  exact (card_lt_card hT).not_ge (min T (mem_filter.mpr
    ⟨mem_powerset.mpr (hT.1.trans i),nt⟩))

end
end Round2.Rule
