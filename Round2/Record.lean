module

public import Mathlib.Order.Interval.Finset.Nat
public import Round2.Exposure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! A backward explanation before the girth argument. Multiplicities count link
occurrences even when the same block or edge appears in two branches. -/
namespace Round2
open Finset
noncomputable section

structure Rule (E : Type) where
  blocks : Finset (Finset E)
  p : ℝ
  f : ℕ
  h : ℕ
  labels : ℕ

namespace Rule
variable {E : Type} (K : Rule E)

def M := 1 + K.labels * (K.h - 1)
def H := 1 + K.f * K.M
def alphabet := Ico 1 (K.labels+1)

def free (w : Data E) (X : Finset E) := X.filter fun e => w.weight e ≤ K.p
def danger (w : Data E) (X : Finset E) (b : Bool) :=
  ∀ e ∈ X, K.p < w.weight e → w.color e = b

def opposite (w : Data E) (X : Finset E) (b : Bool) :=
  X.filter fun e => w.color e ≠ b

def Entry (w : Data E) (X : Finset E) (b : Bool) (e : E) :=
  e ∈ X ∧ w.color e = b ∧ w.weight e ≤ K.p ∧
    ∀ a ∈ X, w.color a = b → a ≠ e → w.weight e < w.weight a

def Stop (w : Data E) (X : Finset E) (b : Bool) :=
  ∀ e ∈ X, w.color e = b → K.p < w.weight e

/-- The root has no incoming link in this multiset. Each strict descendant
contributes its own link once. Every immediate subtree already fits M. -/
inductive Record (U : Finset E) (w : Data E) :
    Finset E → Bool → Multiset ℕ → Prop
  | node (X : Finset E) (b : Bool) (I : Finset E)
      (Y : E → Finset E) (D : E → Multiset ℕ)
      (valid : X ∈ K.blocks) (inside : X ⊆ U)
      (opp : I = opposite w X b) (arity : I.card < K.f)
      (children : ∀ e ∈ I, Record U w (Y e) (!b) (D e))
      (short : ∀ e ∈ I, (D e).card + 1 ≤ K.M)
      (entry : ∀ e ∈ I, K.Entry w (Y e) (!b) e) :
      Record U w X b (∑ e ∈ I, w.tag e ::ₘ D e)

/-- An intrinsic variant of avoidance. Here all raw explanations are excluded
at the stopping sizes, even before removing those that fail the tree geometry.
Ties and tags outside the alphabet are excluded on U. -/
structure Safe (U : Finset E) (w : Data E) : Prop where
  labels_ok : ∀ e ∈ U, w.tag e ∈ K.alphabet
  strict : Set.InjOn w.weight ↑U
  scarce : ∀ X ∈ K.blocks, X ⊆ U → ∀ b, K.danger w X b → (K.free w X).card < K.f
  no_repeat : ∀ X b T, K.Record U w X b T → T.card+1 ≤ K.H →
    ∀ j ∈ K.alphabet, T.count j < K.h
  no_stop : ∀ X b T, K.Record U w X b T → T.card+1 ≤ K.M → ¬ K.Stop w X b

def good (U : Finset E) : Set (Data E) := {w | K.Safe U w}

variable {K} {U : Finset E} {w : Data E} {X : Finset E} {b : Bool} {T : Multiset ℕ}

theorem Record.inside (r : K.Record U w X b T) : X ⊆ U := by
  cases r with | node _ _ _ _ _ _ sub => exact sub

theorem Record.bounded (r : K.Record U w X b T) : T.card + 1 ≤ K.H := by
  cases r with
  | node X b I Y D _ _ _ ha _ hs _ =>
    rw [Multiset.card_sum, H, Nat.add_comm 1]
    apply Nat.add_le_add_right
    refine le_trans (sum_le_card_nsmul _ _ K.M (fun e he => ?_)) ?_
    · rw [Multiset.card_cons]
      exact hs e he
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ha.le

theorem Record.tags (r : K.Record U w X b T) (h : ∀ e ∈ U, w.tag e ∈ K.alphabet) :
    ∀ j ∈ T, j ∈ K.alphabet := by
  induction r with
  | node X b I Y D _ sub ho _ _ _ _ ih =>
    intro j hj
    obtain ⟨e,he,hh⟩ := Multiset.mem_sum.mp hj
    rcases Multiset.mem_cons.mp hh with rfl | hd
    · exact h _ (sub (mem_filter.mp (ho ▸ he : e ∈ opposite w X b)).1)
    · exact ih _ he j hd

/-- Pigeonhole stopping at every flip, rather than after unrolling the run. -/
theorem Safe.short (g : K.Safe U w) (r : K.Record U w X b T) : T.card + 1 ≤ K.M := by
  have h := g.no_repeat X b T r r.bounded
  have cnt : T.card ≤ K.labels * (K.h-1) := by
    rw [← Multiset.sum_count_eq_card (r.tags g.labels_ok)]
    have hcard : K.alphabet.card = K.labels := by simp [alphabet]
    refine (sum_le_card_nsmul _ _ (K.h-1) (fun j hj => ?_)).trans ?_
    · have := h j hj; omega
    · rw [hcard, smul_eq_mul]
  unfold M
  omega

end Rule
end
end Round2
