module

public import Lemma038.StableFibreKeep
public import Lemma038.StableSlot

@[expose] public section

/-! On the order-three plane a single full row forces a complete cross. -/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset Fibre

variable {G : Type*} [AddCommGroup G] {a b : G}

private lemma box_reverse (pl : Plane a b) : Plane (-a) b := by
  refine ⟨neg_ne_zero.mpr pl.a0, pl.b0, fun e => pl.anb (neg_eq_iff_eq_neg.mp e),
    fun e => pl.ab (neg_injective e), ?_, pl.b3⟩
  rw [show -a + -a + -a = -(a+a+a) by abel, pl.a3, neg_zero]

variable [DecidableEq G] {S : Finset G} {x t : G}

private lemma cross_reverse (z u v : G) : cross z (-u) v = cross z u v := by
  ext y
  simp only [mem_cross, Arm, neg_neg]
  tauto

private lemma cross_swap (z u v : G) : cross z u v = cross z v u := by
  ext y
  simp only [mem_cross, Arm]
  tauto

/-- Orient the occupied edge along u. In the two boxes on the other
side, a transverse neighbor would make a progression with the neighbor
x+u and the opposite diagonal. Thus both diagonals must be occupied. -/
private lemma box_axis {u v : G} (ap : Free S) (hx : x ∈ S) (pl : Plane u v)
    (hu : x+u ∈ S)
    (hp : x-u ∈ S ∨ x+v ∈ S ∨ x-u+v ∈ S)
    (hm : x-u ∈ S ∨ x-v ∈ S ∨ x-u-v ∈ S)
    (same : ∀ z, cross z u v = cross z a b) :
    x ∈ wholeCrosses S a b := by
  have back := Grid.behind ap pl.a0 hx hu
  have twice : x+u+(x+u) = x+x-u := by
    rw [show x+u+(x+u) = x+x+(u+u) by abel,
      eq_neg_iff_add_eq_zero.mpr pl.a3, sub_eq_add_neg]
  rcases hp.resolve_left back with hv | dp
  · have dm := (hm.resolve_left back).resolve_left (Grid.behind ap pl.b0 hx hv)
    have e := (ap _ hv _ hu _ dm (by rw [twice]; abel)).1
    exact (pl.ab (add_left_cancel e.symm)).elim
  rcases hm.resolve_left back with hv | dm
  · have e := (ap _ hv _ hu _ dp (by rw [twice]; abel)).1
    rw [sub_eq_add_neg] at e
    exact (pl.anb (add_left_cancel e.symm)).elim
  refine mem_wholeCrosses.mpr ⟨x-u, ?_⟩
  rw [← same (x-u)]
  refine ⟨by simp [cross], ?_⟩
  have across : x-u-u = x+u := by
    rw [sub_sub, eq_neg_iff_add_eq_zero.mpr pl.a3, sub_neg_eq_add]
  intro w hw
  simp only [cross, mem_insert, mem_singleton, sub_add_cancel, across] at hw
  rcases hw with e | e | e | e <;> rw [e] <;> assumption

lemma full_cross (ap : Free S) (pl : Plane a b) (hx : x ∈ S)
    (full : Full S (square t a b) x) : x ∈ wholeCrosses S a b := by
  have f := plane_four t pl
  have box_mem {p q : G} (h : p ∈ S) (e : p = q) : q ∈ S := e ▸ h
  have mm : x-a ∈ S ∨ x-b ∈ S ∨ x-a-b ∈ S := by
    obtain ⟨j,hj,n,h⟩ := full t f.ha
    rcases f.cases j hj with e | e | e | e <;> subst j
    · exact (n rfl).elim
    · exact .inl (box_mem h (by abel))
    · exact .inr (.inl (box_mem h (by abel)))
    · exact .inr (.inr (box_mem h (by abel)))
  have pm : x+a ∈ S ∨ x-b ∈ S ∨ x+a-b ∈ S := by
    obtain ⟨j,hj,n,h⟩ := full (t+a) f.hb
    rcases f.cases j hj with e | e | e | e <;> subst j
    · exact .inl (box_mem h (by abel))
    · exact (n rfl).elim
    · exact .inr (.inr (box_mem h (by abel)))
    · exact .inr (.inl (box_mem h (by abel)))
  have mp : x-a ∈ S ∨ x+b ∈ S ∨ x-a+b ∈ S := by
    obtain ⟨j,hj,n,h⟩ := full (t+b) f.hc
    rcases f.cases j hj with e | e | e | e <;> subst j
    · exact .inr (.inl (box_mem h (by abel)))
    · exact .inr (.inr (box_mem h (by abel)))
    · exact (n rfl).elim
    · exact .inl (box_mem h (by abel))
  have pp : x+a ∈ S ∨ x+b ∈ S ∨ x+a+b ∈ S := by
    obtain ⟨j,hj,n,h⟩ := full (t+a+b) f.hd
    rcases f.cases j hj with e | e | e | e <;> subst j
    · exact .inr (.inr (box_mem h (by abel)))
    · exact .inr (.inl (box_mem h (by abel)))
    · exact .inl (box_mem h (by abel))
    · exact (n rfl).elim
  by_cases pa : x+a ∈ S
  · exact box_axis ap hx pl pa mp mm (fun _ => rfl)
  by_cases ma : x-a ∈ S
  · refine box_axis ap hx (box_reverse pl) ?_ ?_ ?_ ?_
    · rwa [← sub_eq_add_neg]
    · rwa [sub_neg_eq_add]
    · rwa [sub_neg_eq_add]
    · exact fun z => cross_reverse z a b
  have sw : Plane b a := ⟨pl.b0, pl.a0, pl.ab.symm,
    fun e => pl.anb (neg_eq_iff_eq_neg.mp e.symm), pl.b3, pl.a3⟩
  have swap_box {P Q R : Prop} (h : P ∨ Q ∨ R) : Q ∨ P ∨ R := by
    rcases h with p | q | r
    · exact .inr (.inl p)
    · exact .inl q
    · exact .inr (.inr r)
  by_cases pb : x+b ∈ S
  · refine box_axis ap hx sw pb ?_ ?_ ?_
    · rw [show x-b+a = x+a-b by abel]
      exact swap_box pm
    · rw [show x-b-a = x-a-b by abel]
      exact swap_box mm
    · exact fun z => cross_swap z b a
  by_cases mb : x-b ∈ S
  · refine box_axis ap hx (box_reverse sw) ?_ ?_ ?_ ?_
    · rwa [← sub_eq_add_neg]
    · rw [sub_neg_eq_add, show x+b+a = x+a+b by abel]
      exact swap_box pp
    · rw [sub_neg_eq_add, show x+b-a = x-a+b by abel]
      exact swap_box mp
    · exact fun z => (cross_reverse z b a).trans (cross_swap z b a)
  have dp := (pp.resolve_left pa).resolve_left pb
  have dm := (mm.resolve_left ma).resolve_left mb
  have e := (ap _ dp _ hx _ dm (by abel)).1
  rw [add_assoc] at e
  exact (pl.anb (eq_neg_of_add_eq_zero_left (add_left_cancel
    (e.trans (add_zero x).symm)))).elim

end AbelianFour.Stability.Recognition
