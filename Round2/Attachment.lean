module

public import Round2.Minimum
public import Round2.Rank
public import Round2.Numeric

@[expose] public section

namespace Round2
open Finset Real Filter Topology
noncomputable section

/-- The minimum-density cost is normalized out here. A leaf has group size m. -/
theorem leaf_sum {I : Type} (A : Finset I) (rank : I → ℕ)
    (inj : Function.Injective rank) {u : ℝ} (hu : 0 ≤ u) {m d : ℕ}
    (hd : 0 < d) (hA : A.card ≤ d) :
    (∑ i ∈ A, averaged (u * (earlier A rank i / (d:ℝ))) (↑(m-1:ℕ)/(m:ℝ))) / d ≤
      B u + 1/d := by
  have ha : ((m-1:ℕ) : ℝ) / (m:ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  exact le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    averaged_leaf (by positivity) ha (show 0 ≤ u * (earlier A rank i / (d:ℝ))
      by positivity)) (by positivity)) (rank_discount A rank inj hu hd hA)

/-- Depletion and exponent loss are simultaneous. The effective degree q may
be zero. The arity a is that of an internal node, whose group size is m-a. -/
theorem branch_average {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ Set.Icc (0:ℝ) 1)
    {m f a : ℕ} (ha : 1 ≤ a) (haf : a ≤ f) (hf : f < m) :
    q * averaged (u*q) (↑(m-1:ℕ)/((m-a:ℕ):ℝ)) ≤
      C u + u * f / (exp 1 * ((m:ℝ)-f)) := by
  let b := ((a:ℝ)-1)/((m:ℝ)-a)
  have ha' : 1 ≤ (a:ℝ) := Nat.one_le_cast.mpr ha
  have haf' : (a:ℝ) ≤ f := Nat.cast_le.mpr haf
  have hf' : (f:ℝ) < m := Nat.cast_lt.mpr hf
  have hp := sub_pos.mpr (haf'.trans_lt hf')
  have hb : 0 ≤ b := div_nonneg (by linarith) hp.le
  have he : ((m-1:ℕ):ℝ)/((m-a:ℕ):ℝ) = 1+b := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_sub (by omega : a ≤ m)]
    unfold b
    field_simp
    ring
  have hl : b ≤ (f:ℝ)/((m:ℝ)-f) :=
    div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hf') (by linarith)
  have q0 := hq.1
  have h1 := mul_le_of_le_one_right hu hq.2
  rw [he]
  refine (mul_le_mul_of_nonneg_left (averaged_internal hb (mul_nonneg hu q0)) q0).trans ?_
  rw [mul_add]
  refine add_le_add (degree_discount _ hq.2) ?_
  refine (mul_le_of_le_one_left (by positivity) hq.2).trans ?_
  calc
    _ ≤ u * ((f:ℝ)/((m:ℝ)-f)) / exp 1 :=
      div_le_div_of_nonneg_right (mul_le_mul h1 hl hb hu) (exp_pos _).le
    _ = _ := by rw [← mul_div_assoc, div_div, mul_comm _ (exp 1)]

namespace Standard
def throughCount (x : ℝ) (k : ℕ) := (⌊threshold x k⌋₊ - 2).choose (k-2)
def load (x : ℝ) (k : ℕ) := Edge.loadAt ⌊threshold x k⌋₊ k
def arity (m : ℕ) := ⌈1000 * log m⌉₊

theorem bound_m : Tendsto (fun k : ℕ => k.choose 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 3] with k hk using Nat.cast_le (α := ℝ) |>.mp (size_bounds hk).1

theorem vanishing_price : Tendsto (fun k : ℕ => Aux.price (k.choose 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2 / (2:ℝ)^(k.choose 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp bound_m)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with _ h using (Edge.price_eq h).symm

theorem inverse_degree {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => 1 / (throughCount x k : ℝ)) atTop (𝓝 0) := by
  have h := vanishing_price.div (Edge.load_limit hx) hx.ne'
  rw [zero_div] at h
  refine h.congr fun k => ?_
  rw [Pi.div_apply,Edge.loadAt,throughCount]
  unfold Aux.price
  have a : 0 < (1/2:ℝ)^(k.choose 2-1) := by positivity
  rw [mul_comm _ ((1/2:ℝ)^(k.choose 2-1)), ← div_div,div_self a.ne']

theorem arity_small :
    Tendsto (fun k : ℕ => arity (k.choose 2) / (k.choose 2 : ℝ)) atTop (𝓝 0) := by
  have h := (cutoff_limit.const_mul 10).add
    (show Tendsto (fun k : ℕ => 1 / (k.choose 2 : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop size_limit)
  rw [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun k => by positivity)) ?_
  filter_upwards [size_limit.eventually (eventually_ge_atTop 1)] with k hk
  have h0 := log_nonneg hk
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1000 * log (k.choose 2) by positivity)
  rw [arity,cutoff]
  refine (div_le_div_of_nonneg_right hc.le (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem arity_loss :
    Tendsto (fun k : ℕ => (arity (k.choose 2) : ℝ) / ((k.choose 2 : ℝ) - arity (k.choose 2)))
      atTop (𝓝 0) := by
  have h := arity_small.div (arity_small.const_sub 1) (by norm_num)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  rw [Pi.div_apply]
  rw [← div_self hk.ne', ← sub_div, div_div_div_cancel_right₀ hk.ne']

/-- Both inequalities (C) at the actual floor and the chosen fixed rates. -/
def Attachment (x : ℝ) (p : Rates) (k : ℕ) :=
  let u := p.α * load x k
  let m := k.choose 2
  exp (p.α*p.τ) * (B u + 1 / (throughCount x k : ℝ)) + 2 / √(k:ℝ) < p.β ∧
  exp (p.α*p.τ) * (C u + u * arity m / (exp 1 * ((m:ℝ)-arity m))) + 2 / √(k:ℝ) < p.c

theorem attachment {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, Attachment x p k := by
  have h : Tendsto (fun k => p.α * load x k) atTop (𝓝 (p.α*x)) :=
    (Edge.load_limit c.pos).const_mul _
  have ht : Tendsto (fun k : ℕ => 2 / √(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he := (((continuous_B.continuousAt.tendsto.comp h).add (inverse_degree c.pos)).const_mul
    (exp (p.α*p.τ))).add ht
  have hi := (((continuous_C.continuousAt.tendsto.comp h).add
    ((h.mul arity_loss).div_const (exp 1))).const_mul (exp (p.α*p.τ))).add ht
  simp only [mul_zero,zero_div,add_zero] at he hi
  filter_upwards [he.eventually_lt_const c.leaf, hi.eventually_lt_const c.internal] with k a b
  refine ⟨a,?_⟩
  dsimp only [Function.comp_apply] at b ⊢
  rwa [← mul_div_assoc, div_div, mul_comm _ (exp 1)] at b

end Standard
end
end Round2
