module

public import Round2.Arithmetic
public import Round2.Target

@[expose] public section

namespace Round2
open Real Filter Topology
noncomputable section

structure Rates where
  α : ℝ
  γ : ℝ
  τ : ℝ
  β : ℝ
  c : ℝ
  z : ℝ
  a : ℝ
  v : ℝ
  labels : ℕ

structure Cert (x : ℝ) (p : Rates) : Prop where
  pos : 0 < x
  al : 0 < p.α
  gap : p.α < p.γ
  ga : p.γ < 1
  ta : 0 < p.τ
  radius : x < p.z
  apos : 0 < p.a
  vpos : 0 < p.v
  tags : 2 ≤ p.labels
  leaf : exp (p.α*p.τ) * B (p.α*x) < p.β
  internal : exp (p.α*p.τ) * C (p.α*x) < p.c
  beta_lt : p.β < 1
  c_lt : p.c < 1
  clean : p.z*(p.β + p.c*(exp p.a-1)) < p.a
  active : p.z*(exp (p.a+p.v)/p.labels + exp p.a*(exp p.v-1)) < p.v
  path : p.z*exp (p.a+p.v) < 1

def fixed : Rates :=
  ⟨0.999, 0.9995, 0.0001, 0.9035, 0.8155, 0.4251, 0.845, 0.005, 65536⟩

theorem cert_fixed : Cert (17/40) fixed := by
  obtain ⟨hb,hc⟩ := fixed_discounts
  obtain ⟨ha,hv,hp⟩ := fixed_rates
  constructor <;> norm_num [fixed] at * <;> linarith

/-- The local certificate is strong enough to put 17/40 strictly below xi. -/
theorem cert_below {x : ℝ} {p : Rates} (s : Cert x p) : x < xi := by
  have hz := s.pos.trans s.radius
  have he : 1 < exp p.a := one_lt_exp_iff.mpr s.apos
  have he' := exp_lt_exp.mpr (show p.a < p.a+p.v by linarith [s.vpos])
  have hxe := (mul_lt_mul_of_pos_right s.radius (exp_pos p.a)).trans
    ((mul_lt_mul_of_pos_left he' hz).trans s.path)
  have hx1 : x < 1 := lt_of_lt_of_le (lt_mul_of_one_lt_right s.pos he) hxe.le
  have hax : p.α*x < x := mul_lt_of_lt_one_left s.pos (s.gap.trans s.ga)
  have hm := one_le_exp_iff.mpr (mul_pos s.al s.ta).le
  have hb : B x < p.β := (B_strict hax).trans_le
    ((le_mul_of_one_le_left (B_pos _).le hm).trans s.leaf.le)
  have hc : C x < p.c := (C_strict hax).trans_le
    ((le_mul_of_one_le_left (C_pos _).le hm).trans s.internal.le)
  have ha : x * (B x + C x * (exp p.a - 1)) < p.a := by
    have hf := sub_pos.mpr he
    have hmul := mul_lt_mul_of_pos_right hc hf
    have hpos := add_pos (B_pos x) (mul_pos (C_pos x) hf)
    exact (mul_lt_mul s.radius (add_lt_add hb hmul).le hpos hz.le).trans s.clean
  have logbd := log_le_sub_one_of_pos (mul_pos s.pos (exp_pos p.a))
  rw [log_mul s.pos.ne' (exp_pos _).ne', log_exp] at logbd
  have hC : C x < 1 := (C_strict s.pos).trans_eq C_zero
  have neg : F x < 0 := by
    unfold F
    linarith only [ha, logbd, mul_pos (sub_pos.mpr hC) (sub_pos.mpr hxe)]
  by_contra! hx
  have ge := F_increasing.monotoneOn ⟨xi_spec.1.1, xi_spec.1.2.le⟩ ⟨s.pos, hx1.le⟩ hx
  exact neg.not_ge (xi_spec.2 ▸ ge)

theorem fixed_of_family (h : FamilyClaim) : FixedClaim :=
  h _ cert_fixed.pos (cert_below cert_fixed)

theorem enough_tags {z a v : ℝ} (hz : 0 < z) (hv : 0 < v) (hp : z*exp (a+v) < 1) :
    ∃ n : ℕ, 2 ≤ n ∧ z * (exp (a+v)/n + exp a*(exp v-1)) < v := by
  have he := one_sub_le_exp_neg v
  have h : exp v - 1 ≤ exp v * v := by
    have h' := mul_le_mul_of_nonneg_left he (exp_pos v).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h'
    linarith
  have h0 : z * (exp a * (exp v - 1)) < v := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (exp_pos _).le) hz.le).trans_lt ?_
    rw [exp_add] at hp
    linarith only [mul_lt_mul_of_pos_right hp hv]
  let d := v - z * (exp a * (exp v - 1))
  have hd : 0 < d := sub_pos.mpr h0
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (z * exp (a+v) / d))
  obtain ⟨hn1, hn2⟩ := max_lt_iff.mp hn
  have nn : (1 : ℕ) < n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hl : z * exp (a+v) / n < d := by
    rw [div_lt_iff₀ hn0, mul_comm d]
    exact (div_lt_iff₀ hd).mp hn2
  refine ⟨n, nn, ?_⟩
  rw [mul_add, ← mul_div_assoc]
  exact lt_sub_iff_add_lt.mp hl

/-- All parameters, including the integer number of labels, are chosen before k. -/
theorem cert_exists {x : ℝ} (hx : 0 < x) (hxi : x < xi) :
    ∃ p : Rates, Cert x p := by
  have h1 := hxi.trans xi_spec.1.2
  have hF := F_increasing ⟨hx, h1.le⟩ ⟨xi_spec.1.1, xi_spec.1.2.le⟩ hxi
  rw [xi_spec.2] at hF
  let a := fun t : ℝ => -log x - 2*t
  let al := fun t : ℝ => 1-2*t
  let z := fun t : ℝ => x * (1+t/2)
  let b := fun t : ℝ => exp (al t * t) * B (al t*x) + t
  let c := fun t : ℝ => exp (al t * t) * C (al t*x) + t
  let val := fun t : ℝ => z t * (b t + c t * (exp (a t)-1))
  have cv : Continuous val := by unfold val z b c a al; fun_prop
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b al; fun_prop
  have cc : Continuous c := by unfold c al; fun_prop
  have hval : val 0 < a 0 := by
    simp only [val, z, b, c, al, a, mul_zero, sub_zero, zero_div, add_zero,
      mul_one, one_mul, exp_zero, exp_neg, exp_log hx]
    unfold F at hF
    have eq : x * (B x + C x * (x⁻¹-1)) = x*B x + (1-x)*C x := by
      field_simp
    rw [eq]
    linarith
  have hb : b 0 < 1 := by simpa [b, al] using B_strict hx
  have hc : c 0 < 1 := by simpa [c, al] using C_strict hx
  have ha : 0 < a 0 := by simpa [a] using log_neg hx h1
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), val t < a t ∧ b t < 1 ∧ c t < 1 ∧ 0 < a t ∧ t < 1/2 :=
    (cv.continuousAt.eventually_lt ca.continuousAt hval).and
      ((cb.continuousAt.tendsto.eventually_lt_const hb).and
      ((cc.continuousAt.tendsto.eventually_lt_const hc).and
      ((ca.continuousAt.tendsto.eventually_const_lt ha).and (eventually_lt_nhds (by norm_num)))))
  obtain ⟨t, ht, ht0⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  change 0 < t at ht0
  obtain ⟨htv, htb, htc, hta, ht1⟩ := ht
  have hz : x < z t := lt_mul_of_one_lt_right hx (by linarith)
  have path : z t * exp (a t + t) < 1 := by
    have ee : a t + t = -log x + (-t) := by unfold a; ring
    unfold z
    rw [ee, exp_add, exp_neg, exp_log hx, exp_neg]
    have hlt : 1+t/2 < exp t := by linarith [add_one_le_exp t]
    field_simp
    linarith
  obtain ⟨n, hn, active⟩ := enough_tags (hx.trans hz) ht0 path
  refine ⟨⟨al t, 1-t, t, b t, c t, z t, a t, t, n⟩,
    hx, ?_, ?_, ?_, ht0, hz, hta, ht0, hn, ?_, ?_, htb, htc, htv, active, path⟩
  · change 0 < 1-2*t; linarith
  · change 1-2*t < 1-t; linarith
  · change 1-t < 1; linarith
  · exact lt_add_of_pos_right _ ht0
  · exact lt_add_of_pos_right _ ht0

end
end Round2
