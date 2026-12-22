module

public import Round2.Repertoire
public import Round2.Exceptions

@[expose] public section

namespace Round2
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
variable {E V : Type} [DecidableEq E] [Fintype E]
  {S U W : Finset E} {g : Rule E} {J : Finset (Test E)}
  {K : Geometry E V} {B : Finset (Aux E)} {s : Scale}

namespace Aux
open Marking

structure Table (K : Geometry E V) (B : Finset (Aux E)) (J : Finset (Test E))
    (U W : Finset E) where
  trees : Finset (Marking E)
  real : ∀ d ∈ trees, ∃ P ∈ J, Represents K B P U W d
  full : ∀ w ∈ Rule.matchesAny J U W, ∃ d ∈ trees, d.chosen U W w

theorem table_exists (K : Geometry E V) (B : Finset (Aux E)) (J : Finset (Test E))
    (U W : Finset E) : Nonempty (Table K B J U W) := by
  choose D h using (fun P => finite_for_test K B P U W)
  refine ⟨⟨J.biUnion D,?_,?_⟩⟩
  · intro d hd
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hd
    exact ⟨P,hP,(h P).1 _ he⟩
  · rintro w ⟨P,hP,occ⟩
    obtain ⟨d,he,hc⟩ := (h P).2 _ occ
    exact ⟨d,mem_biUnion.mpr ⟨P,hP,he⟩,hc⟩

def supports (g : Rule E) (s : Scale) (U W : Finset E) :=
  U.powerset.filter (fun S => S.card ≤ g.maxSupport s.m ∧ ¬Disjoint S W)

/-- Each term is indexed either by a minimal failed support, or by a fixed
marked tree. No post-selection conditional probability enters the sum. -/
abbrev Index (D : Table K B J U W) (g : Rule E) (s : Scale) :=
  (↥(supports g s U W)) ⊕ (↥D.trees)

def item (D : Table K B J U W) (g : Rule E) (s : Scale) (n d₂ : ℕ)
    (pin : Set (Data E)) : Index D g s → Term E (Aux E) (Data E)
  | .inl A => exceptionalTerm K g.intrinsic U W B n pin A.val (g.exceptional J A.val W)
  | .inr d => d.val.term K g.intrinsic U W B s n d₂ pin

variable {pin : Set (Data E)} {n d₂ : ℕ}

theorem table_covers (D : Table K B J U W) (unif : ∀ X ∈ g.blocks, X.card = s.m)
    (pin : Set (Data E)) (n d₂ : ℕ) :
    pin ∩ Failure (system K) g.intrinsic U W B ⊆ ⋃ i, (item D g s n d₂ pin i).piece := by
  rintro w ⟨hp,h,notgood⟩
  obtain ⟨S,su,hsize,hit,min⟩ := Rule.failure_minimal notgood h.1 unif
  by_cases ex : w ∈ Rule.matchesAny J S W
  · obtain ⟨P,hP,t,o⟩ := ex
    have ext : t.Occurs P w U W :=
      { o with valid := fun i hi => ⟨(o.valid i hi).1,(o.valid i hi).2.trans su⟩ }
    obtain ⟨d,hd,sel⟩ := D.full w ⟨P,hP,t,ext⟩
    exact Set.mem_iUnion.mpr ⟨.inr ⟨d,hd⟩,hp,h,sel⟩
  · have mem : S ∈ supports g s U W := mem_filter.mpr ⟨mem_powerset.mpr su,hsize,hit⟩
    exact Set.mem_iUnion.mpr ⟨.inl ⟨S,mem⟩,hp,h,min,ex⟩

def sizeCost (g : Rule E) (s : Scale) : ℝ := g.maxSupport s.m
def massCost (g : Rule E) (s : Scale) (W : Finset E) (d₂ : ℕ) : ℝ :=
  let a := sizeCost g s + W.card
  a*s.ell + g.H * (a*d₂*price s.m)

omit [Fintype E] in
theorem table_cost (d₂ : ℕ) (hs : Slack s) (h : S.card ≤ g.maxSupport s.m) (q : ℕ)
    (hq : q ≤ g.H) :
    ((S ∪ W).card : ℝ) * s.ell + q * (((S ∪ W).card : ℝ) * d₂ * price s.m)
      ≤ massCost g s W d₂ := by
  have h1 : ((S ∪ W).card : ℝ) ≤ sizeCost g s + W.card := by
    unfold sizeCost
    exact_mod_cast (card_union_le S W).trans (Nat.add_le_add_right h W.card)
  have he := hs.localMass
  have hp : 0 ≤ price s.m := by unfold price; positivity
  unfold massCost
  dsimp only
  gcongr

structure Ready (K : Geometry E V) (g : Rule E) (B : Finset (Aux E))
    (J : Finset (Test E)) : Prop where
  blocks : g.blocks = K.blocks
  fit : ∀ P ∈ J, Fits K B P
  height : ∀ P ∈ J, P.limit ≤ g.H

variable [NeZero n] {ω : ℝ}

theorem table_sound (D : Table K B J U W) (c : Counts K s ω) (code : Codegree K d₂)
    (hs : Slack s) (old : Valid K U B) (ready : Ready K g B J)
    (hp : MeasurableSet pin) (hl : Local W (fun w => w ∈ pin)) (i : Index D g s) :
    Sound (item D g s n d₂ pin i) (system K) (draw E n) g.intrinsic s U W B
      ((draw E n).real pin) (sizeCost g s) (massCost g s W d₂) := by
  cases i with
  | inl A =>
    obtain ⟨a,b,_⟩ := mem_filter.mp A.property
    apply exceptional_sound (fun _ _ h => Rule.hereditary h) g.local_intrinsic
      g.measurable_intrinsic old hp hl (g.exceptional_meas _ _ _) (g.exceptional_local _ _ _)
      (mem_powerset.mp a) (Nat.cast_le.mpr b)
    simpa using (table_cost (W := W) d₂ hs b 0 (Nat.zero_le _))
  | inr d =>
    obtain ⟨P,hP,w,t,m,sel,mark,defn⟩ := D.real d.val d.property
    have fit := ready.fit _ hP
    have o := sel.1
    have hn := o.size.trans (ready.height P hP)
    have size : t.support.card ≤ g.maxSupport s.m := by
      have a := card_biUnion_le_card_mul t.nodes t.block s.m
        (fun i hi => (c.uniform _ ((fit.blocks _).mp (o.valid i hi).1)).le)
      have h : t.nodes.card ≤ g.H+2*g.M+2 := by omega
      exact a.trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _))
    have hq : d.val.Q.card ≤ g.H := by
      rw [defn]
      exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans hn)
    have ok : d.val.Legal K U W B := by rw [defn]; exact legal_make fit o mark
    have hsize : d.val.tree.support.card ≤ g.maxSupport s.m := by rw [defn]; exact size
    exact Marking.sound c code hs (fun _ _ h => Rule.hereditary h) g.local_intrinsic
      g.measurable_intrinsic old ok hp hl (Nat.cast_le.mpr hsize) (table_cost d₂ hs hsize _ hq)

end Aux
end
end Round2
