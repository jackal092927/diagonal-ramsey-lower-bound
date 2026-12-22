module

public import Round2.BranchInputs
public import Round2.PacketOps

@[expose] public section

namespace Round2
open Finset
open scoped Classical
noncomputable section
abbrev Stamp (E : Type) := Finset (Finset E × Set (Data E))
abbrev Side (E : Type) := E × Stamp E
abbrev Above (E : Type) := Option (E × Prop) × Stamp E

namespace Stamp
variable {E : Type} [DecidableEq E]

def conditions (P : Test E) (G : Finset E) (c : Bool) (a : Option (E × Prop)) : Set (Data E) :=
  {w | (∀ e ∈ G, w.color e = c) ∧ match a with
    | none => P.terminal → ∀ e ∈ G, P.p < w.weight e
    | some (v,j) => w.weight v ≤ P.p ∧
      (∀ e ∈ G, e ≠ v → w.weight v < w.weight e) ∧ (w.tag v = P.tag ↔ j)}

def combine (P : Test E) (Y : Finset E) (c : Bool) (C : Finset E)
    (S : Finset (Side E)) (a : Above E) : Stamp E :=
  insert (Y,conditions P (Y \ (C ∪ S.image Prod.fst)) c a.1) ((S.biUnion Prod.snd) ∪ a.2)

def child (P : Test E) (Y : Finset E) (c : Bool) (v : E) (j : Prop) (S : Finset (Side E)) :
    Side E := (v,combine P Y c ∅ S (some (v,j),∅))

end Stamp

namespace Aux.Marking
variable {E : Type} [DecidableEq E] {P : Test E} {d e : Marking E} {w z : Data E}
  {U W : Finset E}

def via (d : Marking E) (i : ℕ) : Option (E × Prop) :=
  if i = 0 then none else some (d.tree.link i,i ∈ d.tagged)

def row (d : Marking E) (i : ℕ) := (d.tree.block i,d.accepts i)
def stamp (d : Marking E) (S : Finset ℕ) : Stamp E := S.image d.row
def signature (d : Marking E) := d.stamp d.tree.nodes

theorem condition_eq (d : Marking E) (i : ℕ) :
    Stamp.conditions d.test (d.tree.group i) (d.tree.color i) (d.via i) = d.accepts i := by
  ext w
  by_cases h : i = 0 <;> simp [via,Stamp.conditions,accepts,h]

theorem row_inj (o : d.tree.Occurs d.test w U W) :
    Set.InjOn d.row ↑d.tree.nodes :=
  fun _ hi _ hj eq => o.distinct _ hi _ hj (congrArg Prod.fst eq)

theorem key_of_signature (o : d.tree.Occurs d.test w U W) (r : e.tree.Occurs e.test z U W)
    (t : d.test = e.test) (h : d.signature = e.signature) : d.key = e.key := by
  have cost (a : Marking E) (inj : Set.InjOn a.row ↑a.tree.nodes) :
      a.tree.cost a.test = ∑ i ∈ a.signature, a.test.rank i.1 := by
    rw [signature,stamp,sum_image inj]
    rfl
  have eq (a : Marking E) : a.tree.nodes.image a.accepts = a.signature.image Prod.snd := by
    rw [signature,stamp,image_image]
    rfl
  have sz (a : Marking E) (inj : Set.InjOn a.row ↑a.tree.nodes) :
      a.tree.nodes.card = a.signature.card := (card_image_iff.mpr inj).symm
  rw [key,key,sz d (row_inj o),sz e (row_inj r),cost d (row_inj o),cost e (row_inj r),
    eq,eq,h,t]

end Aux.Marking
end
end Round2
