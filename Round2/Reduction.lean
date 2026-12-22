module

public import Round2.Numeric
public import Round2.Headroom

@[expose] public section

namespace Round2
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section
namespace Params
variable (u : Params)

def Scenario (U W : Finset u.E) (B : Finset (Aux u.E)) (pin : Set (Data u.E)) :=
  (∃ x ∈ U, W = {x} ∧ B = ∅ ∧ pin = Set.univ) ∨
  (∃ a, Aux.Valid u.K U (insert a B) ∧ a ∉ B ∧ (B.image Aux.pivot).card ≤ u.s.cap ∧
    W = a.supp ∧ pin = a.event)

def Enumerated :=
  ∀ U W B pin, u.Scenario U W B pin →
    Nonempty (Aux.ListOfTerms u.F u.law u.G u.s U W B (u.law.real pin)
      (pin ∩ Failure u.F u.G U W B))

/-- The local integral inequality in the two exposure regimes. -/
def Priced :=
  ∀ U W B pin, u.Scenario U W B pin →
    Aux.Budget u.K u.tests u.s u.allTests u.labels u.d₂ U W B pin

theorem prepare (room : u.Space) {U W B pin} (h : u.Scenario U W B pin) :
    Aux.Valid u.K U B ∧ Aux.Ready u.K u.tests B u.allTests ∧
      MeasurableSet pin ∧ Local W (fun w => w ∈ pin) := by
  rcases h with ⟨x,_,rfl,rfl,rfl⟩ | ⟨a,old,_,p,rfl,rfl⟩
  · exact ⟨Aux.Valid.empty,u.ready room (by simp),MeasurableSet.univ,fun _ _ _ _ => Set.mem_univ _⟩
  · exact ⟨old.sub (subset_insert _ _),u.ready room p,a.measurable,a.event_local⟩

theorem enumerated (h : u.Numeric) (space : u.Space) : u.Enumerated := by
  letI : NeZero u.labels := ⟨h.tags⟩
  intro U W B pin scenario
  obtain ⟨old,ready,hp,hl⟩ := u.prepare space scenario
  exact Aux.enumeration_exists (u.counts h) (u.codegree h) h.slack old ready hp hl

theorem covered (h : u.Numeric) (space : u.Space) (price : u.Priced) :
    u.Single ∧ u.Pinned := by
  letI : NeZero u.labels := ⟨h.tags⟩
  have get (U W B pin) (scenario : u.Scenario U W B pin) :
      Nonempty (Cover u.F u.law u.G u.s U W B (u.law.real pin)
        (pin ∩ Failure u.F u.G U W B)) := by
    obtain ⟨old,ready,hp,hl⟩ := u.prepare space scenario
    exact Aux.cover_of_budget (u.counts h) (u.codegree h) h.slack old ready hp hl
      (price U W B pin scenario)
  constructor
  · intro U x hx
    have he : Failure u.F u.G U {x} ∅ = u.G (U.erase x) \ u.G U := by
      ext w
      simp [Failure,joint,retain,sdiff_singleton_eq_erase]
    have h0 : u.law.real Set.univ = 1 := probReal_univ (μ := draw u.E u.labels)
    simpa only [Set.univ_inter,he,h0] using
      get U {x} ∅ Set.univ (.inl ⟨x,hx,rfl,rfl,rfl⟩)
  · intro U a B old fresh small
    exact get U a.supp B a.event (.inr ⟨a,old,fresh,small,rfl,rfl⟩)

end Params
namespace Standard

theorem enumerated {x : ℝ} {p : Rates} (c : Cert x p) :
    ∀ᶠ k in atTop, (params x p k).Enumerated := by
  filter_upwards [numeric c,space x p] with k a b using (params x p k).enumerated a b

theorem fixed_enumerated : ∀ᶠ k in atTop, (params (17/40) fixed k).Enumerated :=
  enumerated cert_fixed

theorem family_enumerated (x : ℝ) (hx : 0 < x) (hxi : x < xi) :
    ∃ p : Rates, Cert x p ∧ ∀ᶠ k in atTop, (params x p k).Enumerated := by
  obtain ⟨p,c⟩ := cert_exists hx hxi
  exact ⟨p,c,enumerated c⟩

def LocalBound (x : ℝ) (p : Rates) := ∀ᶠ k in atTop, (params x p k).Priced

theorem lower_of_local {x : ℝ} {p : Rates} (c : Cert x p) (localBound : LocalBound x p) :
    Lower x := by
  apply from_covers c
  filter_upwards [numeric c,space x p,localBound] with k a b h using (params x p k).covered a b h

theorem fixed_of_local (h : LocalBound (17/40) fixed) : FixedClaim :=
  lower_of_local cert_fixed h

theorem family_of_local
    (h : ∀ x : ℝ, 0 < x → x < xi → ∃ p, Cert x p ∧ LocalBound x p) :
    FamilyClaim ∧ LimitClaim := by
  have f : FamilyClaim := by
    intro x hx hxi
    obtain ⟨p,c,l⟩ := h x hx hxi
    exact lower_of_local c l
  exact ⟨f,family_to_limit f⟩

end Standard
end
end Round2
