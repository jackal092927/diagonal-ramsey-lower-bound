module

public import Round2.Mass
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Finset Real
noncomputable section
namespace Round2

/-- The auxiliary events can be indexed by an infinite type (real thresholds).
Only admissible finite subfamilies are used. -/
structure Events (E A Ω : Type) where
  supp : A → Finset E
  pivot : A → E
  event : A → Set Ω
  valid : Finset E → Finset A → Prop

structure Scale where
  m : ℕ
  cap : ℕ
  ell : ℝ
  eta : ℝ
  tau : ℝ
  alpha : ℝ
  gamma : ℝ
  delta : ℝ
  eps : ℝ
  r : ℝ

def error (s : Scale) (r a e : ℝ) :=
  exp (r * s.m) * e + exp ((r + a * s.ell) * (2 * s.m)) * s.eta

structure Slack (s : Scale) : Prop where
  price : 0 ≤ s.r
  localMass : 0 ≤ s.ell
  overlap : 0 ≤ s.eta
  epsilon : 0 ≤ s.eps
  cutoff : 0 ≤ s.tau
  positive : 0 ≤ s.alpha
  gap : s.alpha < s.gamma
  single : s.eps ≤ s.delta
  deletion : exp (-s.r) ≤ 1 - s.delta
  first : error s 0 s.gamma 0 ≤ 1 - s.gamma
  second : error s s.r s.alpha s.eps ≤ 1 - s.alpha

variable {E A Ω : Type} [DecidableEq E] [Fintype E] [DecidableEq A] [MeasurableSpace Ω]
variable (F : Events E A Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (H : Finset E → Set Ω)

def q (a : A) := μ.real (F.event a)

def joint (U : Finset E) (B : Finset A) : Set Ω :=
  {w | w ∈ H U ∧ ∀ a ∈ B, w ∉ F.event a}

def touch (B : Finset A) (I : Finset E) : Finset A :=
  B.filter fun a => ¬ Disjoint (F.supp a) I

def goal (a t : ℝ) (U : Finset E) (B : Finset A) : ℝ :=
  μ.real (H U) * exp (-a * psi F.pivot (q F μ) t B)

def Bound (a t : ℝ) (U : Finset E) : Prop :=
  ∀ B, F.valid U B → μ.real (joint F H U B) ≤ goal F μ H a t U B

def Delete (r : ℝ) (U : Finset E) : Prop :=
  ∀ x ∈ U, μ.real (H (U.erase x)) ≤ exp r * μ.real (H U)

def Failure (U I : Finset E) (B : Finset A) :=
  joint F H (U \ I) (retain F.supp (U \ I) B) \ H U

def Expose (α τ ε : ℝ) (U : Finset E) (a : A) (B : Finset A) : Prop :=
  μ.real (F.event a ∩ Failure F H U (F.supp a) B) ≤
    q F μ a * (ε * goal F μ H α τ (U \ F.supp a) B)

/-- Inputs local to one or two events. The overlap bound is (5) multiplied
by the probability of a. No conditioned measure on a selected tree occurs. -/
structure Laws (s : Scale) : Prop where
  measurable : ∀ a, MeasurableSet (F.event a)
  subset : ∀ ⦃U B C⦄, F.valid U B → C ⊆ B → F.valid U C
  restrict : ∀ ⦃U V B⦄, V ⊆ U → F.valid U B → F.valid V (retain F.supp V B)
  inside : ∀ ⦃U B⦄, F.valid U B → ∀ a ∈ B, F.supp a ⊆ U
  nonempty : ∀ ⦃U B⦄, F.valid U B → ∀ a ∈ B, (F.supp a).Nonempty
  size : ∀ ⦃U B⦄, F.valid U B → ∀ a ∈ B, (F.supp a).card ≤ s.m
  localMass : ∀ ⦃U B⦄, F.valid U B → ∀ v ∈ U,
    (∑ a ∈ B with v ∈ F.supp a, q F μ a) ≤ s.ell
  overlap : ∀ ⦃U a B⦄, F.valid U (insert a B) → a ∉ B →
    (∑ b ∈ touch F B (F.supp a), μ.real (F.event a ∩ F.event b)) ≤ q F μ a * s.eta

/-- Independence only for a fixed event (or fixed pair) and variables
outside its support. Both the trivial and intrinsic H will use this interface. -/
structure Outside : Prop where
  hereditary : ∀ ⦃U V⦄, V ⊆ U → H U ⊆ H V
  one : ∀ a U B, F.valid U B → Disjoint (F.supp a) U →
    μ.real (F.event a ∩ joint F H U B) = q F μ a * μ.real (joint F H U B)
  two : ∀ a b U B, F.valid U B → Disjoint (F.supp a ∪ F.supp b) U →
    μ.real ((F.event a ∩ F.event b) ∩ joint F H U B) =
      μ.real (F.event a ∩ F.event b) * μ.real (joint F H U B)

variable {F μ H} {s : Scale} {U V I : Finset E} {B C : Finset A}
  {r α τ : ℝ}

omit [DecidableEq E] [Fintype E] [DecidableEq A] in
theorem q_nonneg (F : Events E A Ω) (μ : Measure Ω) (a : A) : 0 ≤ q F μ a :=
  measureReal_nonneg

omit [DecidableEq E] [Fintype E] [DecidableEq A] [MeasurableSpace Ω] in
theorem joint_mono (her : ∀ ⦃U V⦄, V ⊆ U → H U ⊆ H V)
    (h : V ⊆ U) (k : C ⊆ B) : joint F H U B ⊆ joint F H V C :=
  fun _ hw => ⟨her h hw.1, fun a ha => hw.2 a (k ha)⟩

omit [Fintype E] [IsProbabilityMeasure μ] in
theorem delete_many (h : ∀ V ⊆ U, Delete μ H r V) (si : I ⊆ U) :
    μ.real (H (U \ I)) ≤ exp (r * I.card) * μ.real (H U) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    have sub := insert_subset_iff.mp si
    have hv : x ∈ U \ I := mem_sdiff.mpr ⟨sub.1, hx⟩
    have he : U \ insert x I = (U \ I).erase x := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [he, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm, exp_add, mul_assoc]
    exact (h _ sdiff_subset x hv).trans
      (mul_le_mul_of_nonneg_left (ih sub.2) (exp_pos r).le)

omit [DecidableEq A] [IsProbabilityMeasure μ] in
theorem goal_delete (h : ∀ V ⊆ U, Delete μ H r V) (si : I ⊆ U)
    (hr : 0 ≤ r) {m : ℝ} (hm : (I.card : ℝ) ≤ m) :
    goal F μ H α τ (U \ I) B ≤ exp (r * m) * goal F μ H α τ U B := by
  have hd := delete_many h si
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hr)
  unfold goal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd.trans
    (mul_le_mul_of_nonneg_right he measureReal_nonneg)) (exp_pos _).le

omit [IsProbabilityMeasure μ] in
/-- Quantitative (8) and (4) on a strictly smaller set. -/
theorem restrict_bound (law : Laws F μ s) (hs : Slack s)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hv : F.valid U B)
    (del : ∀ V ⊆ U, Delete μ H r V) (small : ∀ V ⊂ U, ∀ D ⊆ B, F.valid V D →
      μ.real (joint F H V D) ≤ goal F μ H α τ V D)
    (si : I ⊆ U) (ne : I.Nonempty) {m : ℝ} (hm : (I.card : ℝ) ≤ m) :
    μ.real (joint F H (U \ I) (retain F.supp (U \ I) B)) ≤
      exp ((r + α * s.ell) * m) * goal F μ H α τ U B := by
  let D := retain F.supp (U \ I) B
  have hd : D ⊆ B := filter_subset _ _
  have h1 := restrict_mass F.supp (q_nonneg F μ) (law.inside hv)
    (fun v hv' => law.localMass hv v (si hv'))
  have h2 := psi_loss F.pivot (q_nonneg F μ) τ hd
  have hp : psi F.pivot (q F μ) τ B - psi F.pivot (q F μ) τ D ≤ m * s.ell :=
    h2.trans (h1.trans (mul_le_mul_of_nonneg_right hm hs.localMass))
  refine (small _ (sdiff_ssubset si ne) _ hd (law.restrict sdiff_subset hv)).trans ?_
  refine (goal_delete del si hr hm).trans ?_
  unfold goal
  rw [mul_left_comm, mul_left_comm (exp ((r + α * s.ell) * m)), ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hp ha]

end Round2
