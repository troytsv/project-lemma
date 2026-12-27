module

public import Lemma038.FourShape

@[expose] public section

/-!
# From even squares to the order-three plane

All rectangles below are labelled in the ambient group. No uniqueness of
coordinates is used. Parity for three successive widths suffices.
-/

namespace AbelianFour
open AbelianTriple

variable {G : Type*} [AddCommGroup G] {S : Finset G} {a b c x : G}

namespace Grid

lemma swap (h : EvenSquare S a b) : EvenSquare S b a := by
  intro y
  rw [add_right_comm y b a]
  have := h y
  tauto

lemma stack (h : EvenSquare S a b) (k : EvenSquare S a c) : EvenSquare S a (b+c) := by
  intro y
  have h' := k (y+b)
  rw [add_right_comm y b a] at h'
  simpa only [add_assoc] using (h y).trans h'

lemma behind (ap : Free S) (a0 : a ≠ 0) (hx : x ∈ S) (ha : x+a ∈ S) :
    x-a ∉ S := by
  intro hn
  have e := (ap (x+a) ha x hx (x-a) hn (by abel)).1
  exact a0 (add_left_cancel (e.trans (add_zero x).symm))

/-- With both backward neighbors empty, the opposite square forces the
backward diagonal. An occupied forward diagonal must therefore be x. -/
lemma diagonal (ap : Free S) (h : EvenSquare S a b) (hx : x ∈ S)
    (na : x-a ∉ S) (nb : x-b ∉ S) (d : x+a+b ∈ S) : x+a = x-b := by
  have u := h (x-a-b)
  rw [show x-a-b+a = x-b by abel, sub_add_cancel, sub_add_cancel] at u
  have back : x-a-b ∈ S := by
    by_contra n
    exact na ((u.mp (iff_of_false n nb)).mpr hx)
  exact eq_sub_iff_add_eq.mpr (ap (x+a+b) d x hx (x-a-b) back (by abel)).1

/-- In particular even a rectangle with dependent sides cannot have three
occupied corners when both steps are nonzero. -/
lemma corner (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (hx : x ∈ S) (ha : x+a ∈ S) : x+b ∉ S := by
  intro hb
  have nb := behind ap b0 hx hb
  have d := ((h x).mp (iff_of_true hx ha)).mp hb
  exact nb ((diagonal ap h hx (behind ap a0 hx ha) nb d) ▸ ha)

/-- Each occupied label is incident with an occupied pair along one axis. -/
lemma neighbor (ap : Free S) (h : EvenSquare S a b) (anb : a ≠ -b) (hx : x ∈ S) :
    (x+a ∈ S ∨ x-a ∈ S) ∨ (x+b ∈ S ∨ x-b ∈ S) := by
  by_contra! n
  obtain ⟨⟨na,ma⟩,nb,mb⟩ := n
  have d : x+a+b ∈ S := by
    by_contra nd
    exact na (((h x).mpr (iff_of_false nb nd)).mp hx)
  have e := diagonal ap h hx ma mb d
  rw [sub_eq_add_neg] at e
  exact anb (add_left_cancel e)

/-- At a live pair x, x+a, each nonzero transverse step b gives a live
point x-a+b. -/
lemma across (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (hx : x ∈ S) (ha : x+a ∈ S) : x-a+b ∈ S := by
  have u := h (x-a)
  rw [sub_add_cancel] at u
  by_contra n
  have e := (u.mpr (iff_of_false n (corner ap h a0 b0 hx ha))).mpr hx
  exact behind ap a0 hx ha e

/-- A pair forces a transverse pair. Three nonzero successive widths would
force a nonconstant progression, so the transverse order is three. -/
lemma turn (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (b2 : b+b ≠ 0) (hx : x ∈ S) (ha : x+a ∈ S) :
    b+b+b = 0 ∧ x-a+b ∈ S ∧ x-a+b+b ∈ S := by
  have p := across ap h a0 b0 hx ha
  have q := across ap (stack h h) a0 b2 hx ha
  rw [← add_assoc] at q
  refine ⟨?_, p, q⟩
  by_contra n
  have r := across ap (stack (stack h h) h) a0 n hx ha
  have e := (ap _ p _ q _ r (by abel)).1
  exact b0 (add_left_cancel (e.symm.trans (add_zero (x-a+b)).symm))

/-- A center and the four positive membership tests, with x on an arm. -/
def Placed (S : Finset G) (a b x : G) : Prop :=
  ∃ z, Arm a b (x-z) ∧ z+a ∈ S ∧ z-a ∈ S ∧ z+b ∈ S ∧ z-b ∈ S

lemma along (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (a2 : a+a ≠ 0) (b2 : b+b ≠ 0) (hx : x ∈ S) (hn : x+a ∈ S ∨ x-a ∈ S) :
    a+a+a = 0 ∧ b+b+b = 0 ∧ Placed S a b x := by
  obtain ⟨w, hw, hwa, loc⟩ : ∃ w ∈ S, w+a ∈ S ∧ (x = w ∨ x = w+a) := by
    rcases hn with hp | hm
    · exact ⟨x, hx, hp, .inl rfl⟩
    · exact ⟨x-a, hm, by rwa [sub_add_cancel], .inr (sub_add_cancel x a).symm⟩
  obtain ⟨b3, p, q⟩ := turn ap h a0 b0 b2 hw hwa
  have a3 := (turn ap (swap h) b0 a0 a2 p q).1
  have e : w-a-a = w+a := by
    rw [sub_sub, eq_neg_iff_add_eq_zero.mpr a3, sub_neg_eq_add]
  rw [add_assoc, eq_neg_iff_add_eq_zero.mpr b3, ← sub_eq_add_neg] at q
  refine ⟨a3, b3, w-a, ?_, by rwa [sub_add_cancel], by rwa [e], p, q⟩
  rcases loc with l | l
  · exact .inl (by rw [l]; abel)
  · exact .inr (.inl (by rw [l, ← e]; abel))

lemma locate (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (anb : a ≠ -b) (a2 : a+a ≠ 0) (b2 : b+b ≠ 0) (hx : x ∈ S) :
    a+a+a = 0 ∧ b+b+b = 0 ∧ Placed S a b x := by
  rcases neighbor ap h anb hx with h₁ | h₂
  · exact along ap h a0 b0 a2 b2 hx h₁
  obtain ⟨b3,a3,z,arm,bp,bm,ap',am⟩ := along ap (swap h) b0 a0 b2 a2 hx h₂
  refine ⟨a3,b3,z,?_,ap',am,bp,bm⟩
  unfold Arm at arm ⊢
  tauto

lemma reverseStep (h : EvenSquare S a b) : EvenSquare S a (-b) := by
  intro y
  have k := h (y-b)
  rw [sub_add_cancel, show y-b+a+b = y+a by abel, show y-b+a = y+a-b by abel] at k
  simpa only [sub_eq_add_neg] using k.symm

lemma emptyCorner (h : EvenSquare S a b) (n : x ∉ S) (ha : x+a ∈ S) (hb : x+b ∈ S) :
    x+a+b ∉ S :=
  fun d => n (((h x).mpr (iff_of_true hb d)).mpr ha)

/-- The center cannot be occupied. Each diagonal is then excluded by the
square joining its two adjacent arms to the center. -/
lemma exactArms (ap : Free S) (h : EvenSquare S a b) (a0 : a ≠ 0)
    (pa : x+a ∈ S) (ma : x-a ∈ S) (pb : x+b ∈ S) (mb : x-b ∈ S)
    {v : G} (hv : InH a b v) : x+v ∈ S ↔ Arm a b v := by
  have n : x ∉ S := fun hx => behind ap a0 hx pa ma
  have rev := swap (reverseStep (swap h))
  rw [sub_eq_add_neg] at ma mb
  constructor
  · intro hx
    rcases hv with rfl | arm | rfl | rfl | rfl | rfl
    · rw [add_zero] at hx
      exact (n hx).elim
    · exact arm
    · rw [← add_assoc] at hx
      exact (emptyCorner h n pa pb hx).elim
    · rw [sub_eq_add_neg, ← add_assoc] at hx
      exact (emptyCorner (reverseStep h) n pa mb hx).elim
    · rw [← add_assoc] at hx
      exact (emptyCorner rev n ma pb hx).elim
    · rw [sub_eq_add_neg, ← add_assoc] at hx
      exact (emptyCorner (reverseStep rev) n ma mb hx).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact pa
    · exact ma
    · exact pb
    · exact mb

end Grid

/-- A nonempty progression-free row set with even square multiplicities
forces independent order-three axes and a cross in every occupied coset.
The nonzero doubles come from the full progression test on the shifts. -/
theorem grid {a b : G} (ap : Free S) (ne : S.Nonempty) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (ab : a ≠ b) (anb : a ≠ -b) (a2 : a+a ≠ 0) (b2 : b+b ≠ 0)
    (parity : EvenSquare S a b) : Plane a b ∧ Crosses S a b := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨a3,b3,_⟩ := Grid.locate ap parity a0 b0 anb a2 b2 hx
  refine ⟨⟨a0,b0,ab,anb,a3,b3⟩, ?_⟩
  intro y hy
  obtain ⟨_,_,z,arm,pa,ma,pb,mb⟩ := Grid.locate ap parity a0 b0 anb a2 b2 hy
  refine ⟨z,arm,?_⟩
  intro u hu
  simpa only [show z+(u-z) = u by abel] using Grid.exactArms ap parity a0 pa ma pb mb hu

end AbelianFour
