module

public import Round2.Routes

@[expose] public section

/-! Connected block families used for exceptional witnesses. The increasing
order of attachment can start at any one of the blocks, including a block
chosen for a special overlap with the pin. -/
namespace Round2.Rule
open Finset
noncomputable section
variable {E : Type} [DecidableEq E] {A B : Finset (Finset E)} {X Y Z : Finset E}
  {x : E} {m : ℕ}

def spanSet (A : Finset (Finset E)) := A.biUnion id

def Joined (A : Finset (Finset E)) :=
  ∀ P : Finset E → Prop,
    (∀ X ∈ A, ∀ Y ∈ A, ¬Disjoint X Y → P X → P Y) →
    ∀ X ∈ A, ∀ Y ∈ A, P X → P Y

omit [DecidableEq E] in
theorem Joined.one (X : Finset E) : Joined {X} := by
  simp [Joined]

theorem Joined.add (h : Joined A) (hy : Y ∈ A) (hz : ¬Disjoint Y Z) : Joined (insert Z A) := by
  intro P step
  have old := h P (fun _ a _ b => step _ (mem_insert_of_mem a) _ (mem_insert_of_mem b))
  have via (T) (ht : T ∈ insert Z A) : P T ↔ P Y := by
    rcases mem_insert.mp ht with rfl | ht'
    · exact ⟨step _ (mem_insert_self _ _) _ (mem_insert_of_mem hy)
        (fun d => hz d.symm),step _ (mem_insert_of_mem hy) _ (mem_insert_self _ _) hz⟩
    · exact ⟨old T ht' Y hy,old Y hy T ht'⟩
  exact fun _ a _ b p => (via _ b).mpr ((via _ a).mp p)

theorem Joined.next (h : Joined A) (hb : B ⊂ A) (hne : B.Nonempty) :
    ∃ Z ∈ A \ B, ¬Disjoint Z (spanSet B) := by
  obtain ⟨X,hx⟩ := hne
  by_contra no
  have step : ∀ X ∈ A, ∀ Y ∈ A, ¬Disjoint X Y → X ∈ B → Y ∈ B := by
    intro F _ T ht hit hf
    obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hit
    by_contra n
    exact no ⟨T,mem_sdiff.mpr ⟨ht,n⟩,not_disjoint_iff.mpr
      ⟨e,he',mem_biUnion.mpr ⟨F,hf,he⟩⟩⟩
  exact hb.2 (fun Y hy => h (· ∈ B) step X (hb.1 hx) Y hy hx)

theorem sub_span (hx : X ∈ A) : X ⊆ spanSet A :=
  fun _ h => mem_biUnion.mpr ⟨X,hx,h⟩

@[simp] theorem span_add (A : Finset (Finset E)) (X : Finset E) :
    spanSet (insert X A) = X ∪ spanSet A := by simp [spanSet]

/-- In a connected family at most m-1 new variables can be added per
attachment. Equality forces the new block to have a unique old variable. -/
theorem add_size (ne : Z ∉ A) (hz : Z.card = m) (old : x ∈ spanSet A) (new : x ∈ Z)
    (le : (spanSet A).card ≤ A.card * (m-1)+1) :
    (spanSet (insert Z A)).card ≤ (insert Z A).card * (m-1)+1 ∧
    ((insert Z A).card * (m-1) < (spanSet (insert Z A)).card →
      A.card * (m-1) < (spanSet A).card ∧ Z ∩ spanSet A = {x}) := by
  have sub : {x} ⊆ Z ∩ spanSet A := singleton_subset_iff.mpr (mem_inter.mpr ⟨new,old⟩)
  have low := card_le_card sub
  rw [card_singleton] at low
  have iden := card_union_add_card_inter Z (spanSet A)
  rw [span_add,card_insert_of_notMem ne,add_mul,one_mul]
  refine ⟨by omega,fun hi => ⟨by omega,?_⟩⟩
  exact (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm

theorem span_bound (h : Joined A) (unif : ∀ Z ∈ A, Z.card = m) (hne : A.Nonempty) :
    (spanSet A).card ≤ A.card * (m-1)+1 := by
  obtain ⟨X,hx⟩ := hne
  let ok (B : Finset (Finset E)) := B ⊆ A ∧ X ∈ B ∧ (spanSet B).card ≤ B.card * (m-1)+1
  let L := A.powerset.filter ok
  have one : {X} ∈ L := by
    have s := singleton_subset_iff.mpr hx
    refine mem_filter.mpr ⟨mem_powerset.mpr s,s,mem_singleton_self _,?_⟩
    simp [spanSet,unif _ hx]
    omega
  obtain ⟨B,hB,max⟩ := exists_max_image L Finset.card ⟨_,one⟩
  obtain ⟨sub,xb,le⟩ := (mem_filter.mp hB).2
  by_cases eq : B = A
  · exact eq ▸ le
  obtain ⟨Z,hz,g⟩ := h.next (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) ⟨X,xb⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  obtain ⟨e,new,old⟩ := not_disjoint_iff.mp g
  have s := insert_subset a sub
  have larger : insert Z B ∈ L := mem_filter.mpr ⟨mem_powerset.mpr s,s,
    mem_insert_of_mem xb,(add_size b (unif _ a) old new le).1⟩
  have := max _ larger
  rw [card_insert_of_notMem b] at this
  omega

open scoped Classical in
theorem Joined.build (h : Joined A) (hx : X ∈ A) (P : Finset (Finset E) → Prop)
    (base : P {X}) (step : ∀ B ⊆ A, X ∈ B → Joined B → P B →
      ∀ Z ∈ A \ B, ¬Disjoint Z (spanSet B) → P (insert Z B)) : P A := by
  let L := A.powerset.filter fun B => X ∈ B ∧ Joined B ∧ P B
  have one : {X} ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
    mem_singleton_self _,Joined.one X,base⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image L Finset.card ⟨_,one⟩
  obtain ⟨bs,xb,join,prop⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp bs
  by_cases eq : B = A
  · exact eq ▸ prop
  obtain ⟨Z,hz,g⟩ := h.next (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) ⟨X,xb⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  obtain ⟨e,new,old⟩ := not_disjoint_iff.mp g
  obtain ⟨Y,hy,he⟩ := mem_biUnion.mp old
  have j := join.add hy (not_disjoint_iff.mpr ⟨e,he,new⟩)
  have big : insert Z B ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset a sub),
    mem_insert_of_mem xb,j,step B sub xb join prop Z hz g⟩
  have := maximal _ big
  rw [card_insert_of_notMem b] at this
  omega

theorem Joined.peel (h : Joined A) (hx : X ∈ A) (size : 2 ≤ A.card) :
    ∃ B, X ∈ B ∧ Joined B ∧ ∃ Z ∉ B, ¬Disjoint Z (spanSet B) ∧ A = insert Z B := by
  revert size
  refine h.build hx (fun F => 2 ≤ F.card →
    ∃ B, X ∈ B ∧ Joined B ∧ ∃ Z ∉ B, ¬Disjoint Z (spanSet B) ∧ F = insert Z B) ?_ ?_
  · simp
  · exact fun B _ xb j _ Z hz g _ => ⟨B,xb,j,Z,(mem_sdiff.mp hz).2,g,rfl⟩

end
end Round2.Rule
