module

public import Round2.FeeScale

@[expose] public section

namespace Round2.Params
open Finset Packet Real
open scoped Classical
noncomputable section
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {d : Aux.Marking u.E} {w : Data u.E}
  {D : Aux.Table u.K B u.allTests U W}

def slice (u : Params) {U W : Finset u.E} {B : Finset (Aux u.E)}
    (D : Aux.Table u.K B u.allTests U W) (P : Test u.E) :=
  D.trees.filter fun d => d.test = P

def testSum (u : Params) {U W : Finset u.E} {B : Finset (Aux u.E)}
    (D : Aux.Table u.K B u.allTests U W) (P : Test u.E) :=
  ∑ d ∈ u.slice D P, 3 * d.shapeCost u.s u.labels

variable (b : u.BranchInputs p ε B U) (c : Cert x p) (e : p.Margin ε)
  (hw : W.card ≤ u.s.m) (inj : Set.InjOn (Aux.Marking.key (E := u.E)) ↑D.trees)
include b

theorem slice_inj (P : Test u.E) (g : Set.InjOn (Aux.Marking.key (E := u.E)) ↑D.trees) :
    Set.InjOn (Aux.Marking.signature (E := u.E)) ↑(u.slice D P) := by
  intro d hd a ha eq
  obtain ⟨d1,d2⟩ := mem_filter.mp hd
  obtain ⟨a1,a2⟩ := mem_filter.mp ha
  obtain ⟨_,f⟩ := get_frame b D d1
  obtain ⟨_,r⟩ := get_frame b D a1
  exact g d1 a1 (Aux.Marking.key_of_signature f.occ r.occ (d2.trans a2.symm) eq)

include c e hw inj

theorem slice_bound (P : Test u.E) :
    ∑ d ∈ u.slice D P, u.treeFee p d ≤ 2 * (u.s.m:ℝ) * pathMax p := by
  refine le_trans ?_ (library_bound c e b P P.limit hw)
  refine Packet.cover _ _ _ (slice_inj b P inj) ?_
  intro d hd
  obtain ⟨a,rfl⟩ := mem_filter.mp hd
  obtain ⟨_,f⟩ := get_frame b D a
  exact f.library_pay b c f.occ.size

theorem test_bound (P : Test u.E) (r : ℝ) (n : 0 ≤ r)
    (h : ∀ d w, u.Frame B U W d w → d.test = P →
      penalty d * (u.radius p)^d.tree.nodes.card ≤ r) :
    u.testSum D P ≤ 3 * u.s.m * pathMax p * r := by
  refine le_trans (b := (3/2*r) * ∑ d ∈ u.slice D P, u.treeFee p d) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨a,z⟩ := mem_filter.mp hd
    obtain ⟨w,f⟩ := get_frame b D a
    rw [f.shape_fee b c]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h d w f z)
      (by norm_num)) (u.treeFee_nn c d)
  refine (mul_le_mul_of_nonneg_left (slice_bound b c e hw inj P) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem terminal_sum (hp : 0 ≤ u.p) (hr : u.radius p ∈ Set.Icc (0:ℝ) 1)
    (pen : (1-u.p)^(u.s.m-u.f) ≤ 1/(u.s.m:ℝ)^50) :
    u.testSum D u.terminal ≤ 3 * u.s.m * pathMax p * (1/(u.s.m:ℝ)^50) := by
  refine test_bound b c e hw inj _ _ (by positivity) ?_
  intro d w f r
  have n : 0 ≤ penalty d := by
    have le := b.num.low
    have th : d.rootThreshold = u.p := by simp [Aux.Marking.rootThreshold,r,terminal]
    rw [penalty,th]
    exact pow_nonneg (by linarith) _
  exact (mul_le_of_le_one_right n (pow_le_one₀ hr.1 hr.2)).trans
    ((f.terminal_penalty b r hp).trans pen)

theorem repeated_sum (hr : u.radius p ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    u.testSum D (u.repeated j) ≤ 3 * u.s.m * pathMax p * (u.radius p)^(u.h+1) := by
  refine test_bound b c e hw inj _ _ (pow_nonneg hr.1 _) ?_
  intro d w f r
  rw [Frame.repeat_penalty j r,one_mul]
  exact pow_le_pow_of_le_one hr.1 hr.2 (f.repeat_size j r)

end
end Round2.Params
