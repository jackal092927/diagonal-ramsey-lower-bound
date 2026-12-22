module

public import Round2.Separation

@[expose] public section

namespace Round2.Rule
open Finset Tree
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E] [Nonempty E]
  {K : Rule E} {U X I : Finset E} {w : Data E} {b : Bool}
  {Y : E → Finset E} {D : E → Multiset ℕ} {a : E → Tree E} {T : Multiset ℕ}

theorem Fan.join (h : K.Fan U w X b I Y D a) :
    K.Trace U w X b (∑ e ∈ I, w.tag e ::ₘ D e) (graft X b I a) := by
  have hr : ∀ e ∈ I, 0 ∈ (a e).nodes := fun _ he => (h.traces _ he).root
  have sizes : ∀ e ∈ I, (a e).nodes.card = (D e).card+1 :=
    fun _ he => (h.traces _ he).size
  have tags : ∀ e ∈ I, ∀ j, ((a e).tagged w j).card = (D e).count j :=
    fun _ he => (h.traces _ he).tags
  refine ⟨graft_root,rfl,rfl,graft_size sizes X b w,graft_tags hr tags X b,
    ?_,?_,?_,?_,?_,fun _ hi _ hj => h.between hi hj,?_,?_⟩
  · intro k hk
    rcases graft_cases hk with rfl | ⟨e,he,i,hi,rfl⟩
    · exact ⟨h.valid,h.inside,h.danger⟩
    · rw [graft_block,graft_color]
      exact (h.traces _ he).valid _ hi
  · intro k hk
    rcases graft_cases hk with rfl | ⟨e,he,i,hi,rfl⟩
    · rw [graft_children hr]
      exact card_image_le.trans_lt h.arity
    · rw [slot_children he]
      exact card_image_le.trans_lt ((h.traces _ he).arity _ hi)
  · intro k hk v
    rcases graft_cases hk with rfl | ⟨e,he,i,hi,rfl⟩
    · rw [graft_group hr,graft_base,graft_paint,h.opp,opposite,mem_sdiff,mem_filter]
      tauto
    · rw [slot_group he,graft_block,graft_color]
      exact (h.traces _ he).groups _ hi _
  · intro k hk hn
    obtain ⟨e,he,i,hi,rfl⟩ := (graft_cases hk).resolve_left hn
    have r := h.traces _ he
    by_cases h0 : i = 0
    · subst i
      rw [graft_parent,if_pos rfl,graft_link,if_pos rfl,graft_color,r.paint]
      exact ⟨graft_root,Nat.pos_of_ne_zero (slot_ne _ _),(h.contrary he).1,by
        rw [graft_paint]; cases b <;> decide⟩
    · obtain ⟨p,q,r,s⟩ := r.parent _ hi h0
      rw [graft_parent,if_neg h0,graft_link,if_neg h0,graft_block,graft_color,graft_color]
      exact ⟨graft_mem.mpr ⟨he,p⟩,slot_mono e q,r,s⟩
  · intro k hk hn
    obtain ⟨e,he,i,hi,rfl⟩ := (graft_cases hk).resolve_left hn
    have r := h.traces _ he
    rw [graft_block,graft_color,graft_link]
    split
    · subst i
      rw [r.base,r.paint]
      exact h.entry _ he
    · exact r.entry _ hi ‹i ≠ 0›
  · intro k hk hn
    obtain ⟨e,he,i,hi,rfl⟩ := (graft_cases hk).resolve_left hn
    obtain ⟨n,v,le,p,_⟩ := h.reach he hi
    refine ⟨n,e,v,?_,(h.contrary he).2,by rw [graft_block]; exact p⟩
    rw [Multiset.card_sum]
    refine le.trans ?_
    simpa only [Multiset.card_cons] using single_le_sum (s := I) (f := fun x => (w.tag x ::ₘ D x).card)
        (fun _ _ => Nat.zero_le _) he
  · intro V hv
    refine .node X b I Y D h.valid (root_support.trans hv) h.opp h.arity ?_ h.short h.entry
    exact fun _ he => (h.traces _ he).recover V ((slot_support he).trans hv)

/-- Unroll a raw explanation with all child records present. No assumptions on
the labels or the number of hits on the exposing set are needed. -/
theorem Record.unroll (r : K.Record U w X b T) (wide : ∀ A ∈ K.blocks, K.f ≤ A.card)
    (s : K.Scarce U w) (cl : K.Clear U w) : ∃ t, K.Trace U w X b T t := by
  classical
  letI : Nonempty (Tree E) := ⟨⟨∅,fun _ => ∅,id,fun _ => Classical.arbitrary E,fun _ => true⟩⟩
  induction r with
  | node X b I Y D hv hx ho ha hc hs he ih =>
    choose! a traces using ih
    exact ⟨_,(show K.Fan U w X b I Y D a from
      ⟨wide,s,cl,hv,hx,ho,ha,hs,he,traces⟩).join⟩

end
end Round2.Rule
