module

public import Round2.TestSum

@[expose] public section

namespace Round2
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Params
variable {u : Params} {p : Rates} {x ε : ℝ} {B : Finset (Aux u.E)}
  {U W : Finset u.E} {D : Aux.Table u.K B u.allTests U W}

theorem marked_bound_all (b : u.BranchInputs p ε B U) (c : Cert x p) (e : p.Margin ε)
    (hw : W.card ≤ u.s.m) (inj : Set.InjOn (Aux.Marking.key (E := u.E)) ↑D.trees)
    (hp : 0 ≤ u.p) (hr : u.radius p ∈ Set.Icc (0:ℝ) 1)
    (pen : (1-u.p)^(u.s.m-u.f) ≤ 1/(u.s.m:ℝ)^50) :
    u.markedSum D ≤ 3 * u.s.m * pathMax p *
      (1/(u.s.m:ℝ)^50 + p.labels * (u.radius p)^(u.h+1)) := by
  have mem (d) (h : d ∈ D.trees) : d.test ∈ u.allTests := by
    obtain ⟨_,f⟩ := get_frame b D h
    exact f.test
  have sumEq : ∑ P ∈ u.allTests, u.testSum D P = u.markedSum D :=
    sum_fiberwise_of_maps_to mem (fun d => 3 * d.shapeCost u.s u.labels)
  have sep : u.terminal ∉ u.tests.alphabet.image u.repeated := by
    intro h
    obtain ⟨j,_,r⟩ := mem_image.mp h
    have e := congrArg Test.terminal r
    simp [terminal,repeated] at e
  rw [←sumEq,allTests,sum_insert sep,mul_add]
  refine add_le_add (terminal_sum b c e hw inj hp hr pen) ?_
  let a := 3 * (u.s.m:ℝ) * pathMax p * (u.radius p)^(u.h+1)
  have an : 0 ≤ a := mul_nonneg (mul_nonneg (by positivity) c.pathMax_nn) (pow_nonneg hr.1 _)
  have count : (u.tests.alphabet.image u.repeated).card ≤ p.labels := by
    refine card_image_le.trans ?_
    change (Ico 1 (u.labels+1)).card ≤ p.labels
    rw [Nat.card_Ico,b.labels]
    omega
  have one (P : Test u.E) (h : P ∈ u.tests.alphabet.image u.repeated) : u.testSum D P ≤ a := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact repeated_sum b c e hw inj hr j
  refine (sum_le_sum one).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) an).trans ?_
  unfold a
  exact le_of_eq (by ring)

end Params

namespace Standard
variable {x : ℝ} {p : Rates}

theorem marked_estimate (c : Cert x p) : MarkedEstimate x p := by
  obtain ⟨ε,e⟩ := c.margin
  filter_upwards [numeric c,inputs c e.eps,terminal_tail,tag_tail c,
    size_limit.eventually (eventually_ge_atTop 1)] with k t b a q m
  intro u U W B pin scenario D inj
  have hp : 0 ≤ u.p :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg m)) (Nat.cast_nonneg _)
  have hr : u.radius p ∈ Set.Icc (0:ℝ) 1 := ⟨q.1.le,q.2.1.le⟩
  exact Params.marked_bound_all (b U W B pin scenario) c e (u.width t scenario) inj hp hr a

theorem count_estimate (c : Cert x p) : CountEstimate x p :=
  count_of_marked c (marked_estimate c)

theorem estimate_D (c : Cert x p) : EstimateD x p :=
  estimate_of_count c (count_estimate c)

theorem lower_of_cert (c : Cert x p) : Lower x :=
  lower_of_local c (price_of_estimate c (estimate_D c))

end Standard
end
end Round2
