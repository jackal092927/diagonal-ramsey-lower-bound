module

public import Round2.Stamps

@[expose] public section

/-! A side branch carries its incoming variable. A path context carries the
incoming link and tag of the current block, together with the data strictly
above the block. Thus the path can be counted starting at the mark. -/
namespace Round2
open Finset Packet
open scoped Classical
noncomputable section

structure Catalog (E : Type) where
  clean : Packet (Side E)
  dirty : Packet (Side E)

namespace Catalog
variable {E : Type}

def all (T : Catalog E) := T.clean.both T.dirty

def mixed (T : Catalog E) := (T.clean.forest true).pair (T.dirty.forest false) (· ∪ ·)

def gather (X : Finset E) (Y : E → Finset (Finset E)) (f : E → Finset E → Catalog E) :
    Catalog E :=
  ⟨pick X fun v => pick (Y v) fun F => (f v F).clean,
   pick X fun v => pick (Y v) fun F => (f v F).dirty⟩

end Catalog

namespace Params
variable (u : Params) (p : Rates) (U : Finset u.E) (B : Finset (Aux u.E)) (P : Test u.E)

def branch (c : Bool) (v : u.E) (Y : Finset u.E) (T : Catalog u.E) : Catalog u.E :=
  let make := Stamp.child P Y c v
  ⟨both (point (make False ∅) (u.factor p * u.branchPrice B U v Y 0))
    ((T.clean.forest false).send (make False) (u.factor p * u.branchPrice B U v Y u.f)),
   both ((T.all.forest true).send (make True) (u.factor p * (1/(p.labels:ℝ))))
     (T.mixed.send (make False) (u.factor p))⟩

def sides : ℕ → Finset u.E → Bool → Catalog u.E
  | 0, _, _ => ⟨Packet.empty _,Packet.empty _⟩
  | n+1, X, c => Catalog.gather X (u.options U)
      fun v Y => u.branch p U B P (!c) v Y (sides n Y (!c))

def joinPath (p : Rates) (r : ℝ) (v : u.E) (Q : Packet (Stamp u.E)) : Packet (Above u.E) :=
  both (Q.send (fun s => (some (v,True),s)) (r * (1/(p.labels:ℝ))))
    (Q.send (fun s => (some (v,False),s)) (r * (1-1/(p.labels:ℝ))))

def path (h : ℕ) : ℕ → Finset u.E → Bool → Packet (Above u.E)
  | 0, _, _ => point (none,∅) 1
  | n+1, X, c => both (point (none,∅) 1)
      (pick X fun v => pick (u.options U v) fun Y =>
        u.joinPath p (u.factor p) v (((u.sides p U B P h Y (!c)).all.forest true).pair
          (path h n Y (!c)) (Stamp.combine P Y (!c) {v})))

def marked (W : Finset u.E) (h : ℕ) (c : Bool) : Packet (Stamp u.E) :=
  pick W fun v => pick (u.options U v) fun Y =>
    (((u.sides p U B P h Y c).all.forest true).pair
      (u.path p U B P h h Y c) (Stamp.combine P Y c ∅)).send id (p.z/u.degreeMaximal)

def library (W : Finset u.E) (h : ℕ) :=
  pick (univ : Finset Bool) (u.marked p U B P W h)

end Params
end
end Round2
