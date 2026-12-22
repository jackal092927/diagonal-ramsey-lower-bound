module

public import Round2.Geometry
public import Round2.Recolor
public import Round2.Patterns
public import Round2.Target

@[expose] public section

namespace Round2
open Finset MeasureTheory Filter
open scoped Classical
noncomputable section

/-- Numerical parameters used for both covers of forbidden configurations
and for their local integral estimates. -/
structure Params where
  k : ℕ
  n : ℕ
  p : ℝ
  f : ℕ
  h : ℕ
  labels : ℕ
  D : ℕ
  L : ℕ
  s : Scale

namespace Params

variable (u : Params)
abbrev E := Edge (Fin u.n)
def K := Edge.geometry (Fin u.n) u.k u.D u.L u.p
def tests : Rule u.E := ⟨u.K.blocks,u.p,u.f,u.h,u.labels⟩
def G := u.tests.intrinsic
def F := Aux.system u.K
def law := draw u.E u.labels

structure Numeric : Prop where
  large : 4 ≤ u.k
  size : u.s.m = u.k.choose 2
  low : u.p ≤ 1/3
  localBound : (Edge.localBound u.n u.k u.D u.L : ℝ) * Aux.price u.s.m ≤ u.s.ell
  overlap : 3*u.s.m*u.s.ell + Edge.overlapBound u.n u.k u.s.m ≤ u.s.eta
  slack : Slack u.s
  pay : u.s.r * (u.n.choose 2 : ℝ) ≤ (u.s.gamma - u.s.alpha) * (u.s.tau * u.s.cap)
  tags : u.labels ≠ 0

def Single : Prop :=
  ∀ U, ∀ x ∈ U, Nonempty
    (Cover u.F u.law u.G u.s U {x} ∅ 1 (u.G (U.erase x) \ u.G U))

def Pinned : Prop :=
  ∀ U a B, Aux.Valid u.K U (insert a B) → a ∉ B → (B.image Aux.pivot).card ≤ u.s.cap →
    Nonempty (Cover u.F u.law u.G u.s U a.supp B (u.law.real a.event)
      (a.event ∩ Failure u.F u.G U a.supp B))

theorem finite_of_covers (b : u.Numeric) (h₁ : u.Single) (h₂ : u.Pinned) :
    0 < u.law.real (u.G univ) ∧ u.n < R u.k := by
  letI : NeZero u.labels := ⟨b.tags⟩
  have c : Aux.Counts u.K u.s (Edge.overlapBound (Fintype.card (Fin u.n)) u.k u.s.m) := by
    exact Edge.counts b.large b.size b.low
      (by rw [Fintype.card_fin]; exact b.localBound)
      (by rw [Fintype.card_fin]; exact b.overlap)
  have ne : ∀ X ∈ u.tests.blocks, X.Nonempty := by
    intro X h
    apply card_pos.mp
    rw [c.uniform _ h]
    exact (show 0 < 2 by decide).trans_le c.large
  have base : u.G ∅ = Set.univ := Rule.intrinsic_empty ne
  have pay : u.s.r * (Fintype.card u.E : ℝ) ≤
      (u.s.gamma - u.s.alpha) * (u.s.tau * u.s.cap) := by
    unfold E
    rw [Edge.card_edges, Fintype.card_fin]
    exact b.pay
  obtain ⟨pos,w,hw⟩ := Aux.positive_of_covers (n := u.labels) (G := u.G) c b.slack
    (fun _ _ sub => Rule.hereditary sub) u.tests.local_intrinsic u.tests.measurable_intrinsic
    base pay h₁ h₂
  exact ⟨pos,Rule.ramsey (K := u.tests) rfl ⟨w,hw.1⟩⟩

/-- This is a reduction. There is no eventual construction in this statement. -/
theorem lower_of_covers (x : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, ∃ v : Params, v.k = k ∧ v.n = ⌊threshold x k⌋₊ ∧
      v.Numeric ∧ v.Single ∧ v.Pinned) : Lower x := by
  unfold Lower
  filter_upwards [h, threshold_nonneg x] with k hk hn
  obtain ⟨v,rfl,he,b,s,t⟩ := hk
  exact (Nat.floor_lt hn).mp (he ▸ (v.finite_of_covers b s t).2)

end Params
end
end Round2
