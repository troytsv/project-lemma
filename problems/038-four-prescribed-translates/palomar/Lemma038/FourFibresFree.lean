module

public import Lemma038.FourShape

@[expose] public section

namespace AbelianFour.Fibre
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] {a b x y z : G}

private lemma axis_order (na : a ≠ 0) (ta : a+a+a = 0) (hx : x=a ∨ x= -a) :
    x ≠ 0 ∧ x+x+x = 0 := by
  rcases hx with rfl | rfl
  · exact ⟨na, ta⟩
  · refine ⟨neg_ne_zero.mpr na, ?_⟩
    rw [show -a + -a + -a = -(a+a+a) by abel, ta, neg_zero]

private lemma axis_pair (hx : x=a ∨ x= -a) (hy : y=a ∨ y= -a) :
    x=y ∨ x+y=0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma same_axis (tx : x+x+x=0) (nz : z≠0) (e : x+y+z=0)
    (h : x=y ∨ x+y=0) : x=y ∧ y=z := by
  rcases h with h | h
  · subst y
    exact ⟨rfl, add_left_cancel (tx.trans e.symm)⟩
  · rw [h, zero_add] at e
    exact (nz e).elim

-- Any three arms include two on one axis. Their sum cannot vanish,
-- since the remaining arm is nonzero and the three arms sum to zero.
private lemma arm_free_of (na : a≠0) (nb : b≠0) (ta : a+a+a=0) (tb : b+b+b=0)
    (hx : Arm a b x) (hy : Arm a b y) (hz : Arm a b z)
    (e : x+z=y+y) : x=y ∧ y=z := by
  have side {u : G} (hu : Arm a b u) : (u=a ∨ u= -a) ∨ (u=b ∨ u= -b) :=
    or_assoc.mpr hu
  have ord {u : G} (hu : Arm a b u) : u≠0 ∧ u+u+u=0 :=
    (side hu).elim (axis_order na ta) (axis_order nb tb)
  have h : (x=y ∨ x+y=0) ∨ (y=z ∨ y+z=0) ∨ (x=z ∨ x+z=0) := by
    rcases side hx with xa | xb <;> rcases side hy with ya | yb
    · exact .inl (axis_pair xa ya)
    · rcases side hz with za | zb
      · exact .inr (.inr (axis_pair xa za))
      · exact .inr (.inl (axis_pair yb zb))
    · rcases side hz with za | zb
      · exact .inr (.inl (axis_pair ya za))
      · exact .inr (.inr (axis_pair xb zb))
    · exact .inl (axis_pair xb yb)
  have h0 : x+z+y=0 := by rw [e]; exact (ord hy).2
  rcases h with h | h | h
  · exact same_axis (ord hx).2 (ord hz).1 ((show x+y+z=x+z+y by abel).trans h0) h
  · obtain ⟨u,v⟩ := same_axis (ord hy).2 (ord hx).1
      ((show y+z+x=x+z+y by abel).trans h0) h
    exact ⟨(u.trans v).symm, u⟩
  · obtain ⟨u,v⟩ := same_axis (ord hx).2 (ord hy).1 h0 h
    exact ⟨u.trans v, v.symm⟩

lemma arm_free (pl : Plane a b) (hx : Arm a b x) (hy : Arm a b y) (hz : Arm a b z)
    (e : x+z=y+y) : x=y ∧ y=z :=
  arm_free_of pl.a0 pl.b0 pl.a3 pl.b3 hx hy hz e

-- With center t-a-b the square is a cross along the two diagonals.
lemma square_free [DecidableEq G] (t : G) (pl : Plane a b) : Free (square t a b) := by
  have n : a+b ≠ 0 := fun h => pl.anb (add_right_cancel (h.trans (neg_add_cancel b).symm))
  have p : (a+b)+(a+b)+(a+b)=0 := by
    rw [show (a+b)+(a+b)+(a+b)=(a+a+a)+(b+b+b) by abel, pl.a3, pl.b3, add_zero]
  have q : (a-b)+(a-b)+(a-b)=0 := by
    rw [show (a-b)+(a-b)+(a-b)=(a+a+a)-(b+b+b) by abel, pl.a3, pl.b3, sub_self]
  have shift {w : G} (hw : w ∈ square t a b) : Arm (a+b) (a-b) (w-(t-a-b)) := by
    simp only [square, mem_insert, mem_singleton] at hw
    unfold Arm
    rcases hw with rfl | rfl | rfl | rfl
    · exact .inl (by abel)
    · refine .inr (.inr (.inr ?_))
      rw [show t+a-(t-a-b)=(a+a+a) + -(a-b) by abel, pl.a3, zero_add]
    · refine .inr (.inr (.inl ?_))
      rw [show t+b-(t-a-b)=(b+b+b)+(a-b) by abel, pl.b3, zero_add]
    · refine .inr (.inl ?_)
      rw [show t+a+b-(t-a-b)=(a+a+a)+(b+b+b) + -(a+b) by abel,
        pl.a3, pl.b3, zero_add, zero_add]
  intro x hx y hy z hz e
  obtain ⟨u,v⟩ := arm_free_of n (sub_ne_zero.mpr pl.ab) p q (shift hx) (shift hy)
    (shift hz) (by
      rw [show x-(t-a-b)+(z-(t-a-b))=x+z-((t-a-b)+(t-a-b)) by abel, e]
      abel)
  simp only [sub_eq_add_neg] at u v
  exact ⟨add_right_cancel u, add_right_cancel v⟩

end AbelianFour.Fibre
