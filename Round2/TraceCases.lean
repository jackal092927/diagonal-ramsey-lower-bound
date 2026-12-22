module

public import Round2.TraceTests

@[expose] public section

namespace Round2
open Finset
open scoped Classical
noncomputable section

namespace Rule
variable {E : Type} [DecidableEq E] {K : Rule E} {U : Finset E} {w : Data E}

def Many (K : Rule E) (U : Finset E) (w : Data E) :=
  U ∈ K.blocks ∧ (∃ b, K.danger w U b) ∧ K.f ≤ (K.free w U).card

theorem minimal_many (hm : w ∈ K.minimal U) (h : ¬ K.Scarce U w) : K.Many U w := by
  unfold Scarce at h
  push Not at h
  obtain ⟨A,hA,sub,b,g,le⟩ := h
  have eq : A = U := by
    by_contra ne
    have hs := (hm.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).1
    exact le.not_gt (hs.scarce _ hA (Subset.refl _) _ g)
  subst A
  exact ⟨hA,⟨b,g⟩,le⟩

end Rule

namespace Params
variable {u : Params} {U W : Finset u.E} {w : Data u.E}

/-- Every stopped raw explanation on a minimal failure either matches a
table test or has at least two hits. The terminal and repeated-tag tests here
are exactly the ones used in the finite enumeration. -/
theorem stopped_multiple (b : u.Numeric) (hf : u.f ≤ u.s.m)
    (ex : w ∈ u.tests.exceptional u.allTests U W) (touch : ¬Disjoint U W)
    (labels : ∀ e ∈ U, w.tag e ∈ u.tests.alphabet) (strict : Set.InjOn w.weight ↑U)
    (s : u.tests.Scarce U w) (cl : u.tests.Clear U w) :
    Rule.MultiTree u.allTests U W w := by
  obtain ⟨e,he,_⟩ := not_disjoint_iff.mp touch
  letI : Nonempty u.E := ⟨e⟩
  have wide (A) (ha : A ∈ u.tests.blocks) : u.tests.f ≤ A.card :=
    hf.trans_eq ((u.counts b).uniform _ ha).symm
  by_contra no
  apply ex.1.1
  refine ⟨⟨labels,strict,s,?_,?_⟩,cl⟩
  · intro X c T r bound j hj
    by_contra! hits
    obtain ⟨t,tr⟩ := r.unroll wide s cl
    exact no (tr.multiple ex touch (P := u.repeated j)
      (mem_insert_of_mem (mem_image_of_mem _ hj)) (fun _ h => h) rfl rfl bound hits
      (fun h => False.elim h) fun _ rr safe =>
        hits.not_gt (safe.no_repeat _ _ _ rr bound j hj))
  · intro X c T r bound stop
    obtain ⟨t,tr⟩ := r.unroll wide s cl
    exact no (tr.multiple ex touch (P := u.terminal) (mem_insert_self _ _)
      (fun _ h => h) rfl rfl (le_min bound r.bounded) (Nat.zero_le _) (fun _ => stop)
      fun _ rr safe => safe.no_stop _ _ _ rr bound stop)

theorem exceptional_cases (b : u.Numeric) (hf : u.f ≤ u.s.m)
    (ex : w ∈ u.tests.exceptional u.allTests U W) (touch : ¬Disjoint U W)
    (labels : ∀ e ∈ U, w.tag e ∈ u.tests.alphabet) (strict : Set.InjOn w.weight ↑U) :
    u.tests.Many U w ∨ ¬ u.tests.Clear U w ∨ Rule.MultiTree u.allTests U W w := by
  by_cases s : u.tests.Scarce U w
  · by_cases cl : u.tests.Clear U w
    · exact Or.inr (Or.inr (stopped_multiple b hf ex touch labels strict s cl))
    · exact Or.inr (Or.inl cl)
  exact Or.inl (Rule.minimal_many ex.1 s)

end Params
end
end Round2
