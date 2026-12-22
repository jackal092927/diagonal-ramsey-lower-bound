module

public import Round2.ScaleBounds

@[expose] public section
open Real Filter Topology

namespace Round2.Standard
noncomputable section

variable {x : ℝ} {p : Rates}

theorem cutoff_limit : Tendsto (fun k : ℕ => cutoff (k.choose 2)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
    size_limit).const_mul 100
  simpa [Function.comp_def, cutoff, mul_div_assoc] using h

theorem delta_limit : Tendsto (fun k : ℕ => delta (k.choose 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 40 ≠ 0)).comp size_limit)

theorem rate_limit :
    Tendsto (fun k : ℕ => 2 * delta (k.choose 2) * (k.choose 2 : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2 / (k.choose 2 : ℝ)^39) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp size_limit)
  apply h.congr'
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  rw [delta]
  field_simp

theorem local_limit :
    Tendsto (fun k : ℕ => ell (k.choose 2) * (k.choose 2 : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 3 / (k.choose 2 : ℝ)^8) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp size_limit)
  apply h.congr'
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  rw [ell]
  field_simp

theorem error_limit (c : Cert x p) (a : ℝ) {r e : ℕ → ℝ}
    (hr : Tendsto (fun k => r k * (k.choose 2 : ℝ)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => error (params x p k).s (r k) a (e k)) atTop (𝓝 0) := by
  have ho := Edge.overlap_limit c.pos ((cert_below c).trans xi_spec.1.2)
  have h := (hr.rexp.mul he).add ((((hr.add (local_limit.const_mul a)).const_mul 2).rexp).mul
    ((local_limit.const_mul 3).add ho))
  simp only [mul_zero,add_zero] at h
  refine h.congr fun k => ?_
  simp only [error, params, scale, eta]
  ring_nf

theorem slack (c : Cert x p) : ∀ᶠ k in atTop, Slack (params x p k).s := by
  have h1 := error_limit c p.γ (r := fun _ => 0) (e := fun _ => 0)
    (by simp) tendsto_const_nhds
  have h2 := error_limit c p.α (r := fun k => 2*delta (k.choose 2))
    rate_limit delta_limit
  filter_upwards [h1.eventually_lt_const (sub_pos.mpr c.ga),
    h2.eventually_lt_const (sub_pos.mpr (c.gap.trans c.ga)),
    delta_limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with k ha hb hd
  have hd0 : 0 ≤ delta (k.choose 2) := by unfold delta; positivity
  have he : 0 ≤ ell (k.choose 2) := by unfold ell; positivity
  exact ⟨mul_nonneg (by norm_num) hd0,he,
    add_nonneg (mul_nonneg (by positivity) he) (Edge.overlap_nn _ _ _),hd0,
    c.ta.le,c.al.le,c.gap,le_rfl,deletion hd0 hd.le,ha.le,hb.le⟩

/-- All non-cover inputs to the finite theorem hold eventually with the given
parameters. We reserve half the count cap for new pivots, and use eps = delta. -/
theorem numeric (c : Cert x p) : ∀ᶠ k in atTop, (params x p k).Numeric := by
  have hx1 := (cert_below c).trans xi_spec.1.2
  have ha := mul_pos (sub_pos.mpr c.gap) c.ta
  have hbig := ((tendsto_pow_atTop (by decide : 27 ≠ 0)).comp size_limit).const_mul_atTop ha
  filter_upwards [eventually_ge_atTop 4, k_le_threshold x, (Edge.load_limit c.pos).eventually_lt_const hx1,
    cutoff_limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/3), slack c, room x,
    hbig.eventually (eventually_ge_atTop 4), size_limit.eventually (eventually_gt_atTop 0)]
    with k hk hn hl hp hs hr hb hm
  refine ⟨hk,rfl,hp.le,local_bound hk (Nat.le_floor hn) hl.le,le_rfl,hs,?_,?_⟩
  · have h := pay hm ha hb hr
    rw [mul_assoc (p.γ - p.α)] at h
    exact h
  · change p.labels ≠ 0
    have := c.tags; omega

def Covers (x : ℝ) (p : Rates) :=
  ∀ᶠ k in atTop, (params x p k).Single ∧ (params x p k).Pinned

theorem from_covers (c : Cert x p) (h : Covers x p) : Lower x := by
  apply Params.lower_of_covers
  filter_upwards [numeric c,h] with k b a
  exact ⟨params x p k,rfl,rfl,b,a⟩

theorem fixed_reduction (h : Covers (17/40) fixed) : FixedClaim := from_covers cert_fixed h

theorem family_reduction (h : ∀ x p, Cert x p → Covers x p) : FamilyClaim ∧ LimitClaim := by
  have family : FamilyClaim := by
    intro x hx hxi
    obtain ⟨p,c⟩ := cert_exists hx hxi
    exact from_covers c (h x p c)
  exact ⟨family, family_to_limit family⟩

end
end Round2.Standard
