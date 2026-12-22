module

public import Round2.Record
public import Round2.Edges
public import Mathlib.Tactic.Choose
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Round2.Rule
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {K : Rule E} {w : Data E} {C X : Finset E} {b : Bool}

def current (w : Data E) (C : Finset E) (e : E) :=
  if e ∈ C then !w.color e else w.color e

def Mono (w : Data E) (C X : Finset E) (b : Bool) :=
  ∀ e ∈ X, current w C e = b

/-- Finite executions. The chosen variable is the least unchanged free one
in a currently monochromatic block. -/
inductive Run (K : Rule E) (w : Data E) : Finset E → Prop
  | start : Run K w ∅
  | step (C X : Finset E) (b : Bool) (e : E) (prev : Run K w C)
      (valid : X ∈ K.blocks) (mono : Mono w C X b)
      (fresh : e ∉ C) (entry : K.Entry w X b e) : Run K w (insert e C)

theorem Mono.changed (m : Mono w C X b) {e : E} (he : e ∈ X) :
    e ∈ C ↔ w.color e ≠ b := by
  specialize m e he
  by_cases h : e ∈ C <;> simp [current, h] at m ⊢ <;> cases b <;>
    cases hc : w.color e <;> simp_all

variable [Fintype E]
def History (K : Rule E) (w : Data E) (C : Finset E) :=
  ∀ e ∈ C, ∃ Y T, K.Record univ w Y (w.color e) T ∧ K.Entry w Y (w.color e) e


theorem explain (g : K.Safe univ w) (old : K.History w C)
    (hx : X ∈ K.blocks) (m : Mono w C X b) : ∃ T, K.Record univ w X b T := by
  let I := opposite w X b
  have among : I ⊆ C := fun _ h =>
    (m.changed (mem_filter.mp h).1).mpr (mem_filter.mp h).2
  have col : ∀ e ∈ I, w.color e = !b := by
    intro e he
    have := (mem_filter.mp he).2
    cases b <;> cases hc : w.color e <;> simp_all
  have ch : ∀ e ∈ I, ∃ Y T, K.Record univ w Y (!b) T ∧ K.Entry w Y (!b) e := by
    intro e he
    rw [← col e he]
    exact old e (among he)
  choose! Y D h using ch
  have hf : I ⊆ K.free w X := fun e he =>
    mem_filter.mpr ⟨(mem_filter.mp he).1, (h e he).2.2.2.1⟩
  have danger : K.danger w X b := by
    intro e he hn
    by_contra ne
    exact (not_le.mpr hn) (mem_filter.mp (hf (mem_filter.mpr ⟨he,ne⟩))).2
  have ha := (card_le_card hf).trans_lt (g.scarce _ hx (subset_univ X) b danger)
  exact ⟨_, .node X b I Y D hx (subset_univ _) rfl ha (fun e he => (h e he).1)
    (fun e he => g.short (h e he).1) (fun e he => (h e he).2)⟩

theorem Run.history (r : K.Run w C) (g : K.Safe univ w) : K.History w C := by
  induction r with
  | start => simp [History]
  | step C X b e _ hx hm _ he ih =>
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · obtain ⟨T,hT⟩ := explain g ih hx hm
      rw [he.2.1]
      exact ⟨X,T,hT,he⟩
    · exact ih a h

theorem next_flip (g : K.Safe univ w) (r : K.Run w C)
    (hx : X ∈ K.blocks) (m : Mono w C X b) :
    ∃ e, e ∉ C ∧ K.Run w (insert e C) := by
  obtain ⟨T,ht⟩ := explain g (r.history g) hx m
  have ns := g.no_stop X b T ht (g.short ht)
  let A := X.filter fun e => w.color e = b
  have hn : A.Nonempty := by
    by_contra h
    exact ns (fun e he hc => False.elim (h ⟨e, mem_filter.mpr ⟨he,hc⟩⟩))
  obtain ⟨e,he,low⟩ := exists_min_image A w.weight hn
  obtain ⟨heX,hc⟩ := mem_filter.mp he
  have fresh := mt (m.changed heX).mp (not_not.mpr hc)
  have free : w.weight e ≤ K.p := by
    by_contra! h
    exact ns (fun a ha hc => h.trans_le (low _ (mem_filter.mpr ⟨ha,hc⟩)))
  refine ⟨e,fresh,.step C X b e r hx m fresh ⟨heX,hc,free,?_⟩⟩
  intro a ha hb ne
  exact lt_of_le_of_ne (low _ (mem_filter.mpr ⟨ha,hb⟩))
    (fun eq => ne (g.strict (mem_univ _) (mem_univ _) eq.symm))

/-- Termination by maximum reachable cardinality. A final monochromatic
block would allow a further flip, since a terminal explanation is excluded. -/
theorem extract (g : K.Safe univ w) :
    ∃ C, K.Run w C ∧ ∀ X ∈ K.blocks, ¬ ∃ b, Mono w C X b := by
  classical
  let A := (univ : Finset (Finset E)).filter (K.Run w)
  have h : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,.start⟩⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image A Finset.card h
  have r := (mem_filter.mp hC).2
  refine ⟨C,r,?_⟩
  rintro X hx ⟨b,hm⟩
  obtain ⟨e,he,hR⟩ := next_flip g r hx hm
  have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,hR⟩)
  rw [card_insert_of_notMem he] at hh
  omega

theorem ramsey {n k : ℕ} {K : Rule (Edge (Fin n))}
    (blocks : K.blocks = Edge.blocks (Fin n) k) (g : (K.good univ).Nonempty) : n < R k := by
  obtain ⟨w,hw⟩ := g
  obtain ⟨C,_,hC⟩ := extract hw
  rw [blocks] at hC
  exact Edge.of_coloring (c := current w C) hC

end
end Round2.Rule
