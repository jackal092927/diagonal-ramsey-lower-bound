module

public import Round2.Tree
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Topological node names for joining a family of unrolled records. The
first link out of the root distinguishes the child subtrees. -/
namespace Round2.Tree
open Finset
noncomputable section

variable {E : Type} [Fintype E]
def number (e : E) := (Fintype.equivFin E e).val
theorem number_inj : Function.Injective (number (E := E)) :=
  fun _ _ h => (Fintype.equivFin E).injective (Fin.ext h)

def slot (e : E) (i : ℕ) := Nat.pair i (number e) + 1

variable {i j : ℕ} {e f : E}
@[simp] theorem slot_ne (e : E) (i : ℕ) : slot e i ≠ 0 := Nat.succ_ne_zero _
@[simp] theorem slot_eq : slot e i = slot f j ↔ e = f ∧ i = j := by
  simp only [slot,Nat.add_right_cancel_iff,Nat.pair_eq_pair,number_inj.eq_iff,and_comm]

theorem slot_mono (e : E) : StrictMono (slot e) :=
  fun _ _ h => Nat.succ_lt_succ (Nat.pair_lt_pair_left _ h)

variable [Nonempty E]

def assemble {A : Type} (base : A) (a : E → ℕ → A) : ℕ → A
  | 0 => base
  | i+1 => a (Function.invFun number (Nat.unpair i).2) (Nat.unpair i).1

@[simp] theorem assemble_slot {A : Type} (base : A) (a : E → ℕ → A) (e : E) (i : ℕ) :
    assemble base a (slot e i) = a e i := by
  simp [slot,assemble,Function.leftInverse_invFun number_inj e]

def forest (I : Finset E) (a : E → Tree E) :=
  I.biUnion fun e => (a e).nodes.image (slot e)

def graft (X : Finset E) (b : Bool) (I : Finset E) (a : E → Tree E) : Tree E where
  nodes := insert 0 (forest I a)
  block := assemble X fun e => (a e).block
  parent := assemble 0 fun e i => if i = 0 then 0 else slot e ((a e).parent i)
  link := assemble (Classical.arbitrary E) fun e i => if i = 0 then e else (a e).link i
  color := assemble b fun e => (a e).color

variable {X I : Finset E} {a : E → Tree E} {b : Bool}

omit [Nonempty E] in
theorem mem_forest : i ∈ forest I a ↔ ∃ e ∈ I, ∃ j ∈ (a e).nodes, slot e j = i := by
  simp only [forest,mem_biUnion,mem_image]

omit [Nonempty E] in
@[simp] theorem zero_off (I : Finset E) (a : E → Tree E) : 0 ∉ forest I a := by
  simp [mem_forest]

@[simp] theorem graft_root : 0 ∈ (graft X b I a).nodes := mem_insert_self _ _
theorem graft_cases (h : i ∈ (graft X b I a).nodes) :
    i = 0 ∨ ∃ e ∈ I, ∃ j ∈ (a e).nodes, slot e j = i := by
  rw [← mem_forest]
  exact mem_insert.mp h

@[simp] theorem graft_mem : slot e i ∈ (graft X b I a).nodes ↔ e ∈ I ∧ i ∈ (a e).nodes := by
  simp [graft,mem_forest]

@[simp] theorem graft_base : (graft X b I a).block 0 = X := rfl
@[simp] theorem graft_paint : (graft X b I a).color 0 = b := rfl
@[simp] theorem graft_block : (graft X b I a).block (slot e i) = (a e).block i :=
  assemble_slot X (fun f => (a f).block) _ _
@[simp] theorem graft_color : (graft X b I a).color (slot e i) = (a e).color i :=
  assemble_slot b (fun f => (a f).color) _ _
@[simp] theorem graft_parent : (graft X b I a).parent (slot e i) =
    if i = 0 then 0 else slot e ((a e).parent i) := by simp [graft]
@[simp] theorem graft_link : (graft X b I a).link (slot e i) =
    if i = 0 then e else (a e).link i := by simp [graft]

theorem graft_children (root : ∀ e ∈ I, 0 ∈ (a e).nodes) :
    (graft X b I a).children 0 = I.image (fun e => slot e 0)
    := by
  ext k
  simp only [children,mem_filter,mem_image]
  constructor
  · rintro ⟨h,hn,hp⟩
    obtain ⟨e,he,j,_,rfl⟩ := (graft_cases h).resolve_left hn
    rw [graft_parent] at hp
    split at hp
    · exact ⟨e,he,by subst j; rfl⟩
    · exact (slot_ne _ _ hp).elim
  · rintro ⟨e,he,rfl⟩
    exact ⟨graft_mem.mpr ⟨he,root e he⟩,slot_ne _ _,by simp⟩

theorem slot_children (he : e ∈ I) :
    (graft X b I a).children (slot e i) = ((a e).children i).image (slot e) := by
  ext k
  simp only [children,mem_filter,mem_image]
  constructor
  · rintro ⟨h,hn,hp⟩
    obtain ⟨f,_,j,hj,rfl⟩ := (graft_cases h).resolve_left hn
    rw [graft_parent] at hp
    split at hp
    · exact (slot_ne _ _ hp.symm).elim
    · obtain ⟨rfl,hh⟩ := slot_eq.mp hp
      exact ⟨j,⟨hj,‹j ≠ 0›,hh⟩,rfl⟩
  · rintro ⟨j,⟨hj,hn,hp⟩,rfl⟩
    exact ⟨graft_mem.mpr ⟨he,hj⟩,slot_ne _ _,by rw [graft_parent,if_neg hn,hp]⟩

end
end Round2.Tree
