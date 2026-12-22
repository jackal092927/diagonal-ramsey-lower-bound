module

public import Round2.Cover

@[expose] public section

open Finset MeasureTheory
namespace Round2
noncomputable section
open scoped Classical

structure Geometry (E V : Type) where
  blocks : Finset (Finset E)
  incident : E → V → Prop
  degreeCap : ℕ
  countCap : ℕ
  p : ℝ

structure Aux (E : Type) where
  block : Finset E
  pivot : E
  color : Bool
  threshold : ℝ

namespace Aux
variable {E V : Type} [DecidableEq E]
  {K : Geometry E V} {U W : Finset E} {B C N : Finset (Aux E)}

def supp (a : Aux E) := a.block.erase a.pivot

def event (a : Aux E) : Set (Data E) :=
  {w | ∀ x ∈ a.supp, w.color x = a.color ∧ a.threshold < w.weight x}

def degree (K : Geometry E V) (Q : Finset E) (v : V) :=
  (Q.filter fun e => K.incident e v).card

def fits (K : Geometry E V) (U : Finset E) (a : Aux E) :=
  a.block ∈ K.blocks ∧ a.pivot ∈ a.block ∧ a.pivot ∉ U ∧ a.supp ⊆ U ∧
    0 ≤ a.threshold ∧ a.threshold ≤ K.p

structure Valid (K : Geometry E V) (U : Finset E) (B : Finset (Aux E)) : Prop where
  each : ∀ a ∈ B, fits K U a
  unique : ∀ a ∈ B, ∀ b ∈ B, a.block = b.block → a = b
  count : (B.image pivot).card ≤ K.countCap
  degree : ∀ v, Aux.degree K (B.image pivot) v ≤ K.degreeCap

def system (K : Geometry E V) : Events E (Aux E) (Data E) :=
  ⟨supp, pivot, event, Valid K⟩

omit [DecidableEq E] in
theorem degree_mono {P Q : Finset E} (h : P ⊆ Q) (v : V) :
    degree K P v ≤ degree K Q v :=
  card_le_card (filter_subset_filter _ h)

theorem Valid.empty : Valid K U ∅ := by
  constructor <;> simp [Aux.degree]

theorem Valid.sub (h : Valid K U B) (sub : C ⊆ B) : Valid K U C := by
  have p := image_mono (f := pivot) sub
  exact ⟨fun a ha => h.each a (sub ha), fun a ha b hb => h.unique a (sub ha) b (sub hb),
    (card_le_card p).trans h.count, fun v => (degree_mono p v).trans (h.degree v)⟩

theorem Valid.restrict (h : Valid K U B) (sub : W ⊆ U) :
    Valid K W (retain supp W B) := by
  have k := h.sub (filter_subset (fun a => a.supp ⊆ W) B)
  refine ⟨?_, k.unique, k.count, k.degree⟩
  intro a ha
  obtain ⟨hb, hp, hn, _, ht⟩ := k.each a ha
  exact ⟨hb, hp, fun hw => hn (sub hw), (mem_filter.mp ha).2, ht⟩

theorem joint_local {G : Finset E → Set (Data E)} (loc : ∀ U, Local U (fun w => w ∈ G U))
    (U : Finset E) (B : Finset (Aux E)) :
    Local U (fun w => w ∈ joint (system K) G U (retain supp U B)) := by
  intro w y h hw
  refine ⟨loc _ h hw.1, ?_⟩
  intro a ha ha'
  apply hw.2 a ha
  intro x hx
  obtain ⟨hc, ht, _⟩ := h _ ((mem_filter.mp ha).2 hx)
  rw [hc, ht]
  exact ha' x hx

theorem joint_restrict {G : Finset E → Set (Data E)}
    (her : ∀ ⦃U W⦄, W ⊆ U → G U ⊆ G W) (B : Finset (Aux E))
    (sub : W ⊆ U) :
    joint (system K) G U (retain supp U B) ⊆ joint (system K) G W (retain supp W B) := by
  refine joint_mono her sub ?_
  intro a ha
  obtain ⟨hb, hs⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hb, hs.trans sub⟩

/-- All extra pivots are subject to the *old* degree test. -/
def cool (K : Geometry E V) (B : Finset (Aux E)) (e : E) : Prop :=
  ∀ v, K.incident e v → 2 * degree K (B.image pivot) v ≤ K.degreeCap

theorem degree_room {P Q : Finset E} (hp : ∀ v, degree K P v ≤ K.degreeCap)
    (hq : 2*Q.card ≤ K.degreeCap)
    (cold : ∀ e ∈ Q, ∀ v, K.incident e v → 2 * degree K P v ≤ K.degreeCap)
    (v : V) : degree K (P ∪ Q) v ≤ K.degreeCap := by
  let f := fun e => K.incident e v
  unfold degree
  rw [filter_union]
  rcases (Q.filter f).eq_empty_or_nonempty with he | ⟨e,he⟩
  · change ((P.filter f) ∪ (Q.filter f)).card ≤ _
    rw [he, union_empty]
    exact hp v
  obtain ⟨hem, hei⟩ := mem_filter.mp he
  have h := cold e hem v hei
  unfold degree at h
  have hu := card_union_le (P.filter f) (Q.filter f)
  have hc := card_le_card (filter_subset f Q)
  exact hu.trans (by unfold f at *; omega)

/-- Adding all candidates respects counts, degrees and one event per block
even when two residual supports have many common variables. -/
theorem enlarge (h : Valid K U B) {I : Finset E}
    (fit : ∀ a ∈ N, fits K (U \ I) a)
    (inside : ∀ a ∈ N, a.block ⊆ U)
    (unique : ∀ a ∈ N, ∀ b ∈ N, a.block = b.block → a = b)
    (cnt : (B.image pivot).card + (N.image pivot).card ≤ K.countCap)
    (deg : 2 * (N.image pivot).card ≤ K.degreeCap)
    (hc : ∀ e ∈ N.image pivot, cool K B e) :
    Valid K (U \ I) (retain supp (U \ I) B ∪ N) := by
  have old := h.restrict (sdiff_subset : U \ I ⊆ U)
  have diff : ∀ a ∈ retain supp (U \ I) B, ∀ b ∈ N, a.block ≠ b.block := by
    intro a ha b hb he
    obtain ⟨_, hp, hn, _⟩ := h.each a (mem_filter.mp ha).1
    exact hn (inside b hb (he ▸ hp))
  have sub : (retain supp (U \ I) B ∪ N).image pivot ⊆ B.image pivot ∪ N.image pivot := by
    rw [image_union]
    exact union_subset_union (image_mono (f := pivot) (filter_subset _ _)) (Subset.refl _)
  refine ⟨?_, ?_, (card_le_card sub).trans ((card_union_le _ _).trans cnt), ?_⟩
  · intro a ha
    exact (mem_union.mp ha).elim (old.each a) (fit a)
  · intro a ha b hb eq
    rcases mem_union.mp ha with h1 | h1 <;> rcases mem_union.mp hb with h2 | h2
    · exact old.unique a h1 b h2 eq
    · exact (diff a h1 b h2 eq).elim
    · exact (diff b h2 a h1 eq.symm).elim
    · exact unique a h1 b h2 eq
  · exact fun v => (degree_mono sub v).trans (degree_room h.degree deg hc v)

end Aux
end
end Round2
