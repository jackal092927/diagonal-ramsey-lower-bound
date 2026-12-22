module

public import Round2.ShapeSum

@[expose] public section

namespace Round2.Params
open Finset MeasureTheory Real
open scoped Classical
noncomputable section

variable (u : Params)

def degreeMaximal := (u.n-2).choose (u.k-2)

def options (U : Finset u.E) (v : u.E) :=
  u.K.blocks.filter fun Y => Y ⊆ U ∧ v ∈ Y

theorem options_le (hk : 2 ≤ u.k) (U : Finset u.E) (v : u.E) :
    (u.options U v).card ≤ u.degreeMaximal := by
  have h := Edge.through (V := Fin u.n) v hk
  rw [Fintype.card_fin] at h
  refine le_trans (card_le_card ?_) h
  intro Y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩

def nominal (U : Finset u.E) (v : u.E) (Y : Finset u.E) (a : ℕ) :=
  if a = 0 then earlier (u.options U v) u.rank Y else (u.options U v).card

def attachmentPrice (U : Finset u.E) (v : u.E) (Y : Finset u.E) (a : ℕ) :=
  exp (u.s.alpha*u.s.tau) *
    averaged (u.s.alpha * (u.nominal U v Y a : ℝ) * Aux.price u.s.m)
      (↑(u.s.m-1:ℕ) / ((u.s.m-a:ℕ):ℝ))

theorem available_eq (U : Finset u.E) (t : Tree u.E) (i : ℕ)
    {P : Test u.E} (hp : P ∈ u.allTests) :
    (Aux.available u.K P t U i).card =
      u.nominal U (t.link i) (t.block i) (t.children i).card := by
  have hr : P.rank = u.rank := by
    rcases mem_insert.mp hp with rfl | h
    · rfl
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    rfl
  by_cases h : t.children i = ∅
  · simp only [nominal,h,card_empty,if_true,earlier]
    congr 1
    ext Y
    simp [Aux.available,options,hr,h,and_assoc]
  · simp [nominal,h,Aux.available,options]

variable {u} {U W : Finset u.E} {B : Finset (Aux u.E)}
  {d : Aux.Marking u.E} {i : ℕ}

theorem attachment_eq (D : Aux.Table u.K B u.allTests U W) (b : u.Numeric)
    (space : u.Space) (old : (B.image Aux.pivot).card ≤ u.s.cap)
    (hd : d ∈ D.trees) (hi : i ∈ d.tree.nodes) (hn : i ≠ 0)
    (hq : d.tree.link i ∈ d.Q) :
    d.attachmentCost u.s u.labels i = (tagLaw u.labels).real (d.tagSet i) *
      u.attachmentPrice U (d.tree.link i) (d.tree.block i) (d.tree.children i).card := by
  obtain ⟨P,hP,w,t,m,sel,mark,eq⟩ := D.real d hd
  have fit := (u.ready space old).fit P hP
  have lg : d.Legal u.K U W B := by
    rw [eq]
    exact Aux.Marking.legal_make fit sel.1 mark
  have o : d.tree.Occurs d.test w U W := by rw [eq]; exact sel.1
  obtain ⟨r,hr,ne,hl,_,_,_,cnt⟩ := lg.eligible _ hq
  have er := o.links r hr ne i hi hn hl
  subst r
  have hp : d.test ∈ u.allTests := by rw [eq]; exact hP
  have hc : (d.tree.group i).card = u.s.m - (d.tree.children i).card := by
    have h := (o.group_card hi).trans ((u.counts b).uniform _ (((test_data D b hd).1 _).mp
      (o.valid _ hi).1))
    omega
  rw [Aux.Marking.attachmentCost,Aux.Marking.bonus,Aux.Marking.rate,if_pos hq,if_pos hq,cnt,
    u.available_eq _ _ _ hp,hc,attachmentPrice,mul_assoc]

end
end Round2.Params
