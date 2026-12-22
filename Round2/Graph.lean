module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Round2
open Finset SimpleGraph

def Forces (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet k X)

/-- Elementary two-parameter recursion, used only to justify the minimum. -/
theorem ramsey_aux {V : Type} (G : SimpleGraph V) (k l : ℕ) (S : Finset V)
    (h : 2 ^ (k + l) ≤ S.card) :
    ∃ X ⊆ S, G.IsNClique k X ∨ G.IsNIndepSet l X := by
  classical
  induction k generalizing l S with
  | zero => exact ⟨∅, empty_subset _, Or.inl ⟨by simp, rfl⟩⟩
  | succ k red =>
    induction l generalizing S with
    | zero => exact ⟨∅, empty_subset _, Or.inr ⟨by simp [isIndepSet_iff], rfl⟩⟩
    | succ l blue =>
      obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) h)
      let R := (S.erase v).filter (G.Adj v)
      let B := (S.erase v).filter (fun x => ¬ G.Adj v x)
      have cnt : R.card + B.card = S.card - 1 :=
        (card_filter_add_card_filter_not (G.Adj v)).trans (card_erase_of_mem hv)
      have rs : R ⊆ S.erase v := filter_subset _ _
      have bs : B ⊆ S.erase v := filter_subset _ _
      rw [show k.succ + l.succ = k + l.succ + 1 by omega, pow_succ] at h
      by_cases big : 2 ^ (k + l.succ) ≤ R.card
      · obtain ⟨X, hx, hr | hb⟩ := red l.succ R big
        · have sub := hx.trans rs
          have hn := notMem_mono sub (notMem_erase v S)
          refine ⟨insert v X, insert_subset hv (sub.trans (erase_subset _ _)),
            Or.inl ⟨?_, by rw [card_insert_of_notMem hn, hr.card_eq]⟩⟩
          rw [coe_insert, isClique_insert]
          exact ⟨hr.isClique, fun x h _ => (mem_filter.mp (hx h)).2⟩
        · exact ⟨X, (hx.trans rs).trans (erase_subset _ _), Or.inr hb⟩
      · have hb : 2 ^ (k.succ + l) ≤ B.card := by
          rw [show k.succ + l = k + l.succ by omega]
          omega
        obtain ⟨X, hx, hr | hi⟩ := blue B hb
        · exact ⟨X, (hx.trans bs).trans (erase_subset _ _), Or.inl hr⟩
        · have sub := hx.trans bs
          have hn := notMem_mono sub (notMem_erase v S)
          refine ⟨insert v X, insert_subset hv (sub.trans (erase_subset _ _)),
            Or.inr ⟨?_, by rw [card_insert_of_notMem hn, hi.card_eq]⟩⟩
          rw [coe_insert, ← isClique_compl, isClique_insert, isClique_compl]
          exact ⟨hi.isIndepSet, fun x h hne => ⟨hne, (mem_filter.mp (hx h)).2⟩⟩

theorem exists_forcing (k : ℕ) : ∃ n, Forces k n := by
  refine ⟨2 ^ (k+k), fun G => ?_⟩
  obtain ⟨X, _, h | h⟩ := ramsey_aux G k k univ (by simp)
  · exact Or.inl ⟨X, h⟩
  · exact Or.inr ⟨X, h⟩

open scoped Classical in
noncomputable def R (k : ℕ) : ℕ := Nat.find (exists_forcing k)

theorem R_least (k : ℕ) : IsLeast {n | Forces k n} (R k) := by
  classical
  exact ⟨Nat.find_spec (exists_forcing k), fun _ h => Nat.find_min' (exists_forcing k) h⟩

theorem Forces.mono {k m n : ℕ} (hf : Forces k m) (hle : m ≤ n) : Forces k n := by
  intro G
  let e := Fin.castLEEmb hle
  rcases hf (G.comap e) with ⟨X,h⟩ | ⟨X,h⟩
  · refine Or.inl ⟨X.map e, ?_, (card_map _).trans h.card_eq⟩
    intro a ha b hb ne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact h.isClique hx hy (fun he => ne (congrArg e he))
  · refine Or.inr ⟨X.map e, ?_, (card_map _).trans h.card_eq⟩
    intro a ha b hb ne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact h.isIndepSet hx hy (fun he => ne (congrArg e he))

theorem avoids_iff {k n : ℕ} :
    (∃ G : SimpleGraph (Fin n), (∀ X, ¬ G.IsNClique k X) ∧
      (∀ X, ¬ G.IsNIndepSet k X)) ↔ n < R k := by
  have f : Forces k n ↔ R k ≤ n :=
    ⟨fun h => (R_least k).2 h, fun h => Forces.mono (R_least k).1 h⟩
  rw [← not_le, ← f]
  unfold Forces
  push Not
  rfl

theorem floor_bridge {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (∃ G : SimpleGraph (Fin ⌊x⌋₊), (∀ X, ¬ G.IsNClique k X) ∧
      (∀ X, ¬ G.IsNIndepSet k X)) ↔ x < (R k : ℝ) := by
  rw [avoids_iff, Nat.floor_lt hx]

end Round2
