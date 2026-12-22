module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
The nodes have natural number names in topological order, starting at 0.
Only data on the active finite set of names matter. A frame fixes the links
and desired colours, so pruning does not require renumbering a whole tree.
-/
namespace Round2
open Finset
variable {E : Type} [DecidableEq E]

structure Data (E : Type) where
  color : E → Bool
  weight : E → ℝ
  tag : E → ℕ

structure Test (E : Type) where
  blocks : Finset E → Prop
  rank : Finset E → ℕ
  p : ℝ
  arity : ℕ
  limit : ℕ
  terminal : Prop
  tag : ℕ
  need : ℕ

structure Tree (E : Type) where
  nodes : Finset ℕ
  block : ℕ → Finset E
  parent : ℕ → ℕ
  link : ℕ → E
  color : ℕ → Bool

namespace Tree
def support (t : Tree E) : Finset E := t.nodes.biUnion t.block

def children (t : Tree E) (i : ℕ) :=
  t.nodes.filter fun j => j ≠ 0 ∧ t.parent j = i

def group (t : Tree E) (i : ℕ) : Finset E :=
  t.block i \ (t.children i).image t.link

def tagged (t : Tree E) (w : Data E) (j : ℕ) :=
  t.nodes.filter fun i => i ≠ 0 ∧ w.tag (t.link i) = j

def cost (t : Tree E) (P : Test E) := ∑ i ∈ t.nodes, P.rank (t.block i)

def Earlier (t' t : Tree E) (P : Test E) : Prop :=
  t'.nodes.card < t.nodes.card ∨
  (t'.nodes.card = t.nodes.card ∧ t'.cost P < t.cost P)

structure Occurs (t : Tree E) (P : Test E) (w : Data E) (U W : Finset E) : Prop where
  root : 0 ∈ t.nodes
  size : t.nodes.card ≤ P.limit
  valid : ∀ i ∈ t.nodes, P.blocks (t.block i) ∧ t.block i ⊆ U
  arity : ∀ i ∈ t.nodes, (t.children i).card < P.arity
  parent : ∀ i ∈ t.nodes, i ≠ 0 → t.parent i ∈ t.nodes ∧ t.parent i < i ∧
    t.link i ∈ t.block (t.parent i) ∧ t.color (t.parent i) ≠ t.color i
  links : ∀ i ∈ t.nodes, i ≠ 0 → ∀ j ∈ t.nodes, j ≠ 0 → t.link i = t.link j → i = j
  distinct : ∀ i ∈ t.nodes, ∀ j ∈ t.nodes, t.block i = t.block j → i = j
  meet : ∀ i ∈ t.nodes, ∀ j ∈ t.nodes, i ≠ j → ∀ v ∈ t.block i, v ∈ t.block j →
    (i ≠ 0 ∧ t.parent i = j ∧ t.link i = v) ∨ (j ≠ 0 ∧ t.parent j = i ∧ t.link j = v)
  mono : ∀ i ∈ t.nodes, ∀ v ∈ t.group i, w.color v = t.color i
  entry : ∀ i ∈ t.nodes, i ≠ 0 → t.link i ∈ t.group i ∧ w.weight (t.link i) ≤ P.p ∧
    ∀ v ∈ t.group i, v ≠ t.link i → w.weight (t.link i) < w.weight v
  stop : P.terminal → ∀ v ∈ t.group 0, P.p < w.weight v
  hits : P.need ≤ (t.tagged w P.tag).card
  one : ∃ e, t.support ∩ W = {e}

def Selected (t : Tree E) (P : Test E) (w : Data E) (U W : Finset E) : Prop :=
  t.Occurs P w U W ∧ ∀ s : Tree E, s.Occurs P w U W → ¬ s.Earlier t P

theorem select {P : Test E} {w : Data E} {U W : Finset E}
    (h : ∃ t : Tree E, t.Occurs P w U W) : ∃ t : Tree E, t.Selected P w U W := by
  classical
  have e : ∃ n, ∃ t : Tree E, t.Occurs P w U W ∧ t.nodes.card = n := by
    obtain ⟨t, ht⟩ := h
    exact ⟨_, t, ht, rfl⟩
  have d : ∃ r, ∃ t : Tree E, t.Occurs P w U W ∧
      t.nodes.card = Nat.find e ∧ t.cost P = r := by
    obtain ⟨t, ht, hs⟩ := Nat.find_spec e
    exact ⟨_, t, ht, hs, rfl⟩
  obtain ⟨t, ht, hs, hr⟩ := Nat.find_spec d
  refine ⟨t, ht, ?_⟩
  intro s os lt
  rcases lt with hn | ⟨hn, hc⟩
  · exact (Nat.find_min' e ⟨s, os, rfl⟩).not_gt (hs ▸ hn)
  · exact (Nat.find_min' d ⟨s, os, hn.trans hs, rfl⟩).not_gt (hr ▸ hc)

end Tree
end Round2
