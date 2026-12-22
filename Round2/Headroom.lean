module

public import Round2.ScaleBounds
public import Round2.Budget

@[expose] public section

namespace Round2
open Real Filter Topology Finset
open scoped Classical
noncomputable section

namespace Params
variable (u : Params)

def rank (Y : Finset u.E) : ℕ := (Fintype.equivFin _ Y).val

theorem rank_injective : Function.Injective u.rank :=
  fun _ _ he => (Fintype.equivFin _).injective (Fin.ext he)

def repeated (j : ℕ) : Test u.E :=
  ⟨(· ∈ u.K.blocks),u.rank,u.p,u.f,u.tests.H,False,j,u.h⟩

def terminal : Test u.E :=
  ⟨(· ∈ u.K.blocks),u.rank,u.p,u.f,min u.tests.M u.tests.H,True,1,0⟩

def allTests := insert u.terminal (u.tests.alphabet.image u.repeated)

def Space := u.s.cap + u.tests.H ≤ u.L ∧ 2 * u.tests.H ≤ u.D

def d₂ := (u.n-3).choose (u.k-3)

theorem codegree (b : u.Numeric) : Aux.Codegree u.K u.d₂ := by
  have h := Edge.codegree (V := Fin u.n) (D := u.D) (L := u.L) (p := u.p)
    (show 3 ≤ u.k by have := b.large; omega)
  rw [Fintype.card_fin] at h
  exact h

theorem counts (b : u.Numeric) :
    Aux.Counts u.K u.s (Edge.overlapBound u.n u.k u.s.m) := by
  have h : Aux.Counts u.K u.s (Edge.overlapBound (Fintype.card (Fin u.n)) u.k u.s.m) :=
    Edge.counts b.large b.size b.low (by rw [Fintype.card_fin]; exact b.localBound)
      (by rw [Fintype.card_fin]; exact b.overlap)
  rw [Fintype.card_fin] at h
  exact h

theorem ready (room : u.Space) {B : Finset (Aux u.E)}
    (small : (B.image Aux.pivot).card ≤ u.s.cap) :
    Aux.Ready u.K u.tests B u.allTests := by
  have fact (P) (h : P ∈ u.allTests) : (∀ X, P.blocks X ↔ X ∈ u.K.blocks) ∧
      P.p = u.K.p ∧ P.limit ≤ u.tests.H := by
    rcases mem_insert.mp h with rfl | h'
    · exact ⟨fun _ => Iff.rfl,rfl,min_le_right _ _⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h'
      exact ⟨fun _ => Iff.rfl,rfl,le_rfl⟩
  refine ⟨rfl,?_,fun P h => (fact P h).2.2⟩
  intro P h
  obtain ⟨a,b,d⟩ := fact P h
  exact ⟨a,b,(Nat.add_le_add small d).trans room.1,(Nat.mul_le_mul_left _ d).trans room.2⟩

end Params

namespace Standard

def nodes (m R : ℕ) := 1 + ⌈1000 * log m⌉₊ * (1 + R * (⌈(log m)^2⌉₊-1))
def coeff (R : ℕ) := (1:ℝ) + 1001 * (1 + 2*(R:ℝ))

theorem nodes_bound {m : ℕ} (R : ℕ) (hm : 1 ≤ (m:ℝ)) :
    (nodes m R : ℝ) ≤ coeff R * (m:ℝ)^3 := by
  have h0 := log_nonneg hm
  have h1 := log_le_sub_one_of_pos (zero_lt_one.trans_le hm)
  have hf : (⌈1000 * log m⌉₊ : ℝ) ≤ 1001 * (m:ℝ) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 1000 * log m by positivity)]
  have hh : ((⌈(log m)^2⌉₊-1 : ℕ) : ℝ) ≤ 2*(m:ℝ)^2 := by
    refine (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans ?_
    have b : (log m)^2 ≤ (m:ℝ)^2 := by gcongr; linarith
    nlinarith [Nat.ceil_lt_add_one (sq_nonneg (log m))]
  have hM : 1 + (R:ℝ) * ((⌈(log m)^2⌉₊-1 : ℕ) : ℝ) ≤
      (1 + 2 * (R:ℝ)) * (m:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) R),
      (one_le_pow₀ hm : 1 ≤ (m:ℝ)^2)]
  unfold nodes
  push_cast
  calc
    _ ≤ 1 + 1001 * (m:ℝ) * ((1 + 2 * (R:ℝ)) * (m:ℝ)^2) :=
      add_le_add le_rfl (mul_le_mul hf hM (by positivity) (by positivity))
    _ ≤ _ := by
      unfold coeff
      linarith only [(one_le_pow₀ hm : 1 ≤ (m:ℝ)^3)]

theorem space_of_large {m n R : ℕ} (hm : 1 ≤ (m:ℝ)) (hn : 1 ≤ (n:ℝ))
    (h : 2 * (nodes m R : ℝ) * (m:ℝ)^13 ≤ n) :
    cap n m + nodes m R ≤ countMax n m ∧ 2 * nodes m R ≤ degreeMax n m := by
  have hp := zero_lt_one.trans_le hm
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_add]
    have hc : (cap n m : ℝ) ≤ (n:ℝ)^2 / (2*(m:ℝ)^13) := Nat.floor_le (by positivity)
    have ht : (nodes m R : ℝ) ≤ (n:ℝ)^2 / (2*(m:ℝ)^13) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith only [hc,ht,show (n:ℝ)^2 / (2*(m:ℝ)^13) * 2 = (n:ℝ)^2 / (m:ℝ)^13 by ring]
  · apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm
      (show (10:ℕ) ≤ 13 by decide)) (by positivity)) h

theorem space (x : ℝ) (p : Rates) : ∀ᶠ k in atTop, (params x p k).Space := by
  have lim := (Edge.power_limit 32).const_mul (2 * coeff p.labels)
  rw [mul_zero] at lim
  filter_upwards [Edge.envelope x, eventually_ge_atTop 3,
    lim.eventually_lt_const zero_lt_one] with k hn hk h
  have hm := (size_bounds hk)
  have hm1 : (1:ℝ) ≤ k.choose 2 := le_trans (by exact_mod_cast (show 1 ≤ k by omega)) hm.1
  have hp := Edge.power_pos k
  have hq : 1 ≤ Edge.power k := Real.one_le_rpow (by norm_num) (by positivity)
  have hn1 := (show 1 ≤ Edge.power k ^ 2 from one_le_pow₀ hq).trans hn.1
  apply space_of_large hm1 hn1
  have hp' : 0 < coeff p.labels := by unfold coeff; positivity
  calc
    _ ≤ 2 * (coeff p.labels * (k.choose 2 : ℝ)^3) * (k.choose 2 : ℝ)^13 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nodes_bound _ hm1)
        (by norm_num)) (by positivity)
    _ = 2 * coeff p.labels * (k.choose 2 : ℝ)^16 := by ring
    _ ≤ 2 * coeff p.labels * ((k:ℝ)^2)^16 := by gcongr; exact hm.2
    _ ≤ Edge.power k := by
      rw [← pow_mul]
      rw [← mul_div_assoc, div_lt_iff₀ hp, one_mul] at h
      exact h.le
    _ ≤ _ := (show Edge.power k ≤ Edge.power k ^ 2 by nlinarith).trans hn.1

end Standard
end
end Round2
