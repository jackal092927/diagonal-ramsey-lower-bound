module

public import Round2.Record

@[expose] public section

namespace Round2.Rule
open Finset
noncomputable section
variable {E : Type}

/-- A non-backtracking incidence walk, measured in block-to-block steps.
The two edge arguments are the first and last links. -/
inductive Walk (P : Finset E → Prop) : ℕ → Finset E → Finset E → E → E → Prop
  | one {X Y : Finset E} {x : E} (a : P X) (b : P Y) (diff : X ≠ Y)
      (left : x ∈ X) (right : x ∈ Y) : Walk P 1 X Y x x
  | snoc {n : ℕ} {X Y Z : Finset E} {x y z : E}
      (path : Walk P n X Y x y) (c : P Z) (diff : Y ≠ Z) (turn : y ≠ z)
      (left : z ∈ Y) (right : z ∈ Z) : Walk P (n+1) X Z x z

theorem Walk.mono {P Q : Finset E → Prop} (h : ∀ X, P X → Q X)
    {n : ℕ} {X Y : Finset E} {x y : E} (p : Walk P n X Y x y) : Walk Q n X Y x y := by
  induction p with
  | one a b d l r => exact .one (h _ a) (h _ b) d l r
  | snoc _ c d t l r ih => exact .snoc ih (h _ c) d t l r

variable (K : Rule E)
def dangerous (U : Finset E) (w : Data E) (X : Finset E) :=
  X ∈ K.blocks ∧ X ⊆ U ∧ ∃ b, K.danger w X b

def Clear (U : Finset E) (w : Data E) :=
  ∀ ⦃n X Y x y⦄, Walk (K.dangerous U w) n X Y x y → n ≤ 2*K.M+1 →
    X ≠ Y ∧ ∀ z ∈ X, z ∈ Y → n = 1 ∧ z = x

def intrinsic (U : Finset E) : Set (Data E) :=
  {w | K.Safe U w ∧ K.Clear U w}

/-- All tests factor through countably many comparison patterns. -/
structure Same (U : Finset E) (w y : Data E) : Prop where
  col : ∀ e ∈ U, w.color e = y.color e
  tag : ∀ e ∈ U, w.tag e = y.tag e
  high : ∀ e ∈ U, K.p < w.weight e ↔ K.p < y.weight e
  lt : ∀ e ∈ U, ∀ a ∈ U, w.weight e < w.weight a ↔ y.weight e < y.weight a

variable {K} {U V X : Finset E} {w y : Data E} {b : Bool}

theorem Same.of_agree (h : Agree U w y) : K.Same U w y :=
  ⟨fun _ he => (h _ he).1, fun _ he => (h _ he).2.2,
   fun _ he => by rw [(h _ he).2.1], fun _ he _ ha => by rw [(h _ he).2.1,(h _ ha).2.1]⟩

theorem Same.danger (s : K.Same U w y) (h : X ⊆ U)
    (d : K.danger w X b) : K.danger y X b :=
  fun _ he ht => (s.col _ (h he)).symm.trans (d _ he ((s.high _ (h he)).mpr ht))

theorem Same.entry (s : K.Same U w y) (h : X ⊆ U) {e : E}
    (d : K.Entry w X b e) : K.Entry y X b e := by
  obtain ⟨he,hc,hw,hl⟩ := d
  refine ⟨he, (s.col _ (h he)).symm.trans hc, ?_, ?_⟩
  · exact le_of_not_gt fun ht => hw.not_gt ((s.high _ (h he)).mpr ht)
  · intro a ha hb ne
    exact (s.lt _ (h he) _ (h ha)).mp (hl _ ha ((s.col _ (h ha)).trans hb) ne)

theorem Record.transport {T : Multiset ℕ} (r : K.Record U w X b T) (sub : U ⊆ V)
    (s : K.Same U w y) : K.Record V y X b T := by
  induction r with
  | node X b I Y D hv hx ho ha hc hs he ih =>
    have i : I ⊆ U := by
      rw [ho]
      exact (filter_subset _ _).trans hx
    rw [sum_congr (s₂ := I) (g := fun e => y.tag e ::ₘ D e) rfl
      (fun e h => congrArg (fun j => j ::ₘ D e) (s.tag _ (i h)))]
    refine .node X b I Y D hv (hx.trans sub) ?_ ha ih hs
      (fun e h => s.entry (hc _ h).inside (he _ h))
    rw [ho]
    exact filter_congr fun e hm => by rw [s.col _ (hx hm)]

theorem descend (g : y ∈ K.intrinsic V) (sub : U ⊆ V) (s : K.Same U w y) :
    w ∈ K.intrinsic U := by
  obtain ⟨a,c⟩ := g
  refine ⟨⟨fun e he => (s.tag _ he).symm ▸ a.labels_ok e (sub he), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he f hf eq
    apply a.strict (sub he) (sub hf)
    exact le_antisymm
      (le_of_not_gt fun h => eq.le.not_gt ((s.lt _ hf _ he).mpr h))
      (le_of_not_gt fun h => eq.ge.not_gt ((s.lt _ he _ hf).mpr h))
  · intro X hX hi b hd
    have h : K.free w X = K.free y X := by
      apply filter_congr
      intro e he
      rw [← not_lt, ← not_lt, s.high _ (hi he)]
    rw [h]
    exact a.scarce X hX (hi.trans sub) b (s.danger hi hd)
  · exact fun X b T ht => a.no_repeat X b T (ht.transport sub s)
  · intro X b T ht hM st
    apply a.no_stop X b T (ht.transport sub s) hM
    exact fun e he hc => (s.high _ (ht.inside he)).mp
      (st e he ((s.col _ (ht.inside he)).trans hc))
  · intro n X Y x z p hn
    apply @c n X Y x z _ hn
    refine p.mono ?_
    rintro A ⟨ha,hi,b,hb⟩
    exact ⟨ha,hi.trans sub,b,s.danger hi hb⟩

theorem hereditary (sub : U ⊆ V) : K.intrinsic V ⊆ K.intrinsic U :=
  fun _ hw => descend hw sub (.of_agree (fun _ _ => ⟨rfl,rfl,rfl⟩))

theorem local_intrinsic (K : Rule E) (U : Finset E) : Local U (fun w => w ∈ K.intrinsic U) :=
  fun _ _ h hw => descend hw (Subset.refl _) (.of_agree (fun _ he =>
    ⟨(h _ he).1.symm, (h _ he).2.1.symm, (h _ he).2.2.symm⟩))

theorem intrinsic_empty (h : ∀ X ∈ K.blocks, X.Nonempty) : K.intrinsic ∅ = Set.univ := by
  have no (X : Finset E) (hv : X ∈ K.blocks) (hi : X ⊆ ∅) : False :=
    (h X hv).ne_empty (subset_empty.mp hi)
  have nr (w : Data E) (X : Finset E) (b : Bool) (T : Multiset ℕ)
      (r : K.Record ∅ w X b T) : False := by
    cases r with | node _ _ _ _ _ hv hi => exact no _ hv hi
  apply Set.eq_univ_of_forall
  intro w
  refine ⟨⟨by simp,by simp,fun X hv hi => (no X hv hi).elim,
    fun X b T r => (nr _ _ _ _ r).elim, fun X b T r => (nr _ _ _ _ r).elim⟩,?_⟩
  intro n X Y x z p _
  cases p with
  | one a => exact (no _ a.1 a.2.1).elim
  | snoc _ c => exact (no _ c.1 c.2.1).elim

end
end Round2.Rule
