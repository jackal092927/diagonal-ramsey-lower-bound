module

public import Round2.Probability

@[expose] public section

namespace Round2.Aux
open Finset MeasureTheory
open scoped Classical
noncomputable section

def price (m : ℕ) := (1/2 : ℝ)^(m-1)

variable {E V : Type} [DecidableEq E] {K : Geometry E V} {s : Scale}
  {U : Finset E} {B : Finset (Aux E)} {a b : Aux E}

def near (K : Geometry E V) (P : Finset E) (v : E) :=
  K.blocks.filter fun Y => v ∈ Y ∧ ∃ e ∈ P, e ≠ v ∧ e ∈ Y

def multiple (X Y : Finset E) (m : ℕ) :=
  if 2 ≤ (Y ∩ X).card then (2 : ℝ)^(Y ∩ X).card * price m else 0

/-- Pure counting requirements for (5) and the local mass. -/
structure Counts (K : Geometry E V) (s : Scale) (ω : ℝ) : Prop where
  uniform : ∀ Y ∈ K.blocks, Y.card = s.m
  large : 2 ≤ s.m
  low : K.p ≤ 1/3
  localCount : ∀ P : Finset E, P.card ≤ K.countCap →
    (∀ v, degree K P v ≤ K.degreeCap) →
    ∀ v, ((near K P v).card : ℝ) * price s.m ≤ s.ell
  multi : ∀ X ∈ K.blocks, ∑ Y ∈ K.blocks.erase X, multiple X Y s.m ≤ ω
  budget : 3*s.m*s.ell + ω ≤ s.eta

variable {ω : ℝ}

theorem supp_size (c : Counts K s ω) (h : fits K U a) : a.supp.card = s.m - 1 := by
  rw [supp, card_erase_of_mem h.2.1, c.uniform _ h.1]

theorem near_count (h : Valid K U B) (v : E) :
    (B.filter fun a => v ∈ a.supp).card ≤ (near K (B.image pivot) v).card := by
  let D := B.filter fun a => v ∈ a.supp
  have inj : Set.InjOn block ↑D :=
    fun a ha b hb => h.unique a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  intro Y hY
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hY
  obtain ⟨hb,hv⟩ := mem_filter.mp ha
  obtain ⟨hn, he⟩ := mem_erase.mp hv
  have hf := h.each a hb
  exact mem_filter.mpr ⟨hf.1, he, a.pivot, mem_image_of_mem _ hb, hn.symm, hf.2.1⟩

variable [Fintype E] {n : ℕ} [NeZero n]

theorem local_mass (c : Counts K s ω) (h : Valid K U B) (v : E) :
    (∑ a ∈ B with v ∈ a.supp, (draw E n).real a.event) ≤ s.ell := by
  let D := B.filter fun a => v ∈ a.supp
  calc
    _ ≤ ∑ _a ∈ D, price s.m := by
      apply sum_le_sum
      intro a ha
      have hf := h.each a (mem_filter.mp ha).1
      obtain ⟨h0,h1⟩ := hf.2.2.2.2
      have ht := h1.trans c.low
      rw [event_price a h0 (by linarith), supp_size c hf, price]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = D.card * price s.m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (near_count h v))
      (show 0 ≤ price s.m by unfold price; positivity)).trans
        (c.localCount _ h.count h.degree v)

theorem pair_price (c : Counts K s ω) (hf : fits K U b) (a : Aux E) :
    (draw E n).real (a.event ∩ b.event) ≤
      (draw E n).real a.event * (3 * (draw E n).real b.event + multiple a.block b.block s.m) := by
  let d := {b with block := b.block \ a.supp}
  have he : d.supp = b.supp \ a.supp := (erase_sdiff_comm _ _ _).symm
  have sub : a.event ∩ b.event ⊆ a.event ∩ d.event := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro x hx
    rw [he] at hx
    exact hw.2 x (mem_sdiff.mp hx).1
  have hd : Disjoint a.supp d.supp := by rw [he]; exact disjoint_sdiff
  refine (measureReal_mono sub).trans ?_
  rw [independent hd a.measurable d.measurable a.event_local d.event_local]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  obtain ⟨h0,h1⟩ := hf.2.2.2.2
  have ht := h1.trans c.low
  let r := (1-b.threshold)/2
  have hr : (1/3 : ℝ) ≤ r := by unfold r; linarith
  have hr1 : r ≤ 1/2 := by unfold r; linarith
  have hr0 : 0 ≤ r := by linarith
  have counts : d.supp.card + (b.supp ∩ a.supp).card = b.supp.card := by
    rw [he]; exact card_sdiff_add_card_inter _ _
  have heq := supp_size c hf
  have overlap := card_le_card (inter_subset_inter (erase_subset b.pivot b.block)
    (erase_subset a.pivot a.block))
  change (b.supp ∩ a.supp).card ≤ (b.block ∩ a.block).card at overlap
  rw [event_price b h0 (by linarith), event_price d h0 (show b.threshold ≤ 1 by linarith)]
  change r^d.supp.card ≤ 3 * r^b.supp.card + multiple a.block b.block s.m
  unfold multiple
  split
  · next big =>
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (pow_le_pow_left₀ hr0 hr1 d.supp.card).trans ?_
    have le := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) overlap
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (show 0 ≤ price s.m by unfold price; positivity))
    unfold price
    rw [← heq, ← counts, pow_add, mul_left_comm, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num,
      one_pow, mul_one]
  · next h =>
    rw [add_zero, ← counts, pow_add, mul_left_comm]
    have ho : (b.supp ∩ a.supp).card ≤ 1 := by omega
    have hh := pow_le_pow_of_le_one hr0 (show r ≤ 1 by linarith) ho
    rw [pow_one] at hh
    exact le_mul_of_one_le_right (by positivity) (by linarith)

omit [Fintype E] in
theorem sum_multiple (c : Counts K s ω) (h : Valid K U (insert a B))
    (hn : a ∉ B) {D : Finset (Aux E)} (hd : D ⊆ B) :
    (∑ b ∈ D, multiple a.block b.block s.m) ≤ ω := by
  have fin := hd.trans (subset_insert a B)
  have inj : Set.InjOn block ↑D := fun b hb d hd => h.unique _ (fin hb) _ (fin hd)
  have sub : D.image block ⊆ K.blocks.erase a.block := by
    intro Y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨?_, (h.each b (fin hb)).1⟩
    intro he
    exact hn ((h.unique _ (fin hb) _ (mem_insert_self _ _) he) ▸ hd hb)
  have hh := c.multi _ (h.each _ (mem_insert_self _ _)).1
  have hs := (sum_le_sum_of_subset_of_nonneg
    (f := fun Y => multiple a.block Y s.m) sub (fun Y _ _ => by
      dsimp only [multiple, price]; split <;> positivity)).trans hh
  rw [sum_image inj] at hs
  exact hs

theorem touch_mass (c : Counts K s ω) (hs : Slack s) (h : Valid K U (insert a B)) :
    (∑ b ∈ touch (system K) B a.supp, (draw E n).real b.event) ≤ s.m * s.ell := by
  have vb := h.sub (subset_insert a B)
  let R := retain supp (U \ a.supp) B
  have inside : ∀ b ∈ B, b.supp ⊆ U := fun b hb => (vb.each _ hb).2.2.2.1
  have bound := restrict_mass supp (fun b : Aux E => measureReal_nonneg (μ := draw E n)
    (s := b.event)) inside (I := a.supp) (fun v _ => local_mass c vb v)
  have eq : touch (system K) B a.supp = B \ R := by
    ext b
    simp only [touch, mem_filter, mem_sdiff, R, retain, subset_sdiff]
    exact ⟨fun h => ⟨h.1, fun k => h.2 k.2.2⟩, fun h => ⟨h.1,
      fun k => h.2 ⟨h.1, inside b h.1, k⟩⟩⟩
  have sub : R ⊆ B := filter_subset _ _
  have card : a.supp.card ≤ s.m := by
    rw [supp_size c (h.each _ (mem_insert_self _ _))]
    omega
  rw [eq]
  have e := sum_sdiff (f := fun b => (draw E n).real b.event) sub
  rw [eq_sub_of_add_eq e]
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) hs.localMass)

theorem laws (c : Counts K s ω) (hs : Slack s) (n : ℕ) [NeZero n] :
    Laws (system K) (draw E n) s := by
  refine ⟨measurable, fun _ _ _ h sub => Valid.sub h sub,
    fun _ _ _ sub h => Valid.restrict h sub, fun _ _ h a ha => (Valid.each h a ha).2.2.2.1,
    ?_, ?_, fun _ _ h v _ => local_mass c h v, ?_⟩
  · intro U B h a ha
    apply card_pos.mp
    change 0 < a.supp.card
    rw [supp_size c (Valid.each h a ha)]
    have := c.large
    omega
  · intro U B h a ha
    change a.supp.card ≤ _
    rw [supp_size c (Valid.each h a ha)]
    omega
  intro U a B h hn
  let D := touch (system K) B a.supp
  have sub : D ⊆ B := filter_subset _ _
  have hv := Valid.sub h (subset_insert a B)
  change (∑ b ∈ D, (draw E n).real (a.event ∩ b.event)) ≤ (draw E n).real a.event * s.eta
  refine le_trans (sum_le_sum (fun b hb =>
    pair_price (n := n) c (hv.each _ (sub hb)) a)) ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hm := touch_mass (n := n) c hs h
  have hw := sum_multiple c h hn sub
  change (∑ b ∈ D, (draw E n).real b.event) ≤ _ at hm
  linarith only [hm, hw, c.budget]

end
end Round2.Aux
