module

public import Lemma038.FourShape

@[expose] public section

namespace AbelianFour.Fibre

variable {G : Type*} [AddCommGroup G] {a b u v : G}

lemma arm_mem (h : Arm a b u) : InH a b u := Or.inr (Or.inl h)

lemma hzero (a b : G) : InH a b 0 := Or.inl rfl

private lemma neg_pair (ht : u+u+u = 0) : -u + -u = u := by
  have hp : u+u = -u := eq_neg_of_add_eq_zero_left ht
  calc
    -u + -u = -(u+u) := by abel
    _ = u := by rw [hp, neg_neg]

/-- A point on either axis may need two equal summands. -/
lemma arm_sum (pl : Plane a b) (h : InH a b v) :
    ∃ x y : G, Arm a b x ∧ Arm a b y ∧ x+y = v := by
  have pa : Arm a b a := Or.inl rfl
  have na : Arm a b (-a) := Or.inr (Or.inl rfl)
  have pb : Arm a b b := Or.inr (Or.inr (Or.inl rfl))
  have nb : Arm a b (-b) := Or.inr (Or.inr (Or.inr rfl))
  unfold InH Arm at h
  rcases h with e | (e | e | e | e) | e | e | e | e <;> rw [e]
  · exact ⟨a, -a, pa, na, by abel⟩
  · exact ⟨-a, -a, na, na, neg_pair pl.a3⟩
  · exact ⟨a, a, pa, pa, eq_neg_of_add_eq_zero_left pl.a3⟩
  · exact ⟨-b, -b, nb, nb, neg_pair pl.b3⟩
  · exact ⟨b, b, pb, pb, eq_neg_of_add_eq_zero_left pl.b3⟩
  · exact ⟨a, b, pa, pb, rfl⟩
  · exact ⟨a, -b, pa, nb, by abel⟩
  · exact ⟨-a, b, na, pb, rfl⟩
  · exact ⟨-a, -b, na, nb, by abel⟩

def Axis (t x : G) : Prop := x = 0 ∨ x = t ∨ x = -t

lemma axes (h : InH a b u) :
    ∃ x y : G, Axis a x ∧ Axis b y ∧ x+y = u := by
  have za : Axis a 0 := Or.inl rfl
  have zb : Axis b 0 := Or.inl rfl
  have pa : Axis a a := Or.inr (Or.inl rfl)
  have na : Axis a (-a) := Or.inr (Or.inr rfl)
  have pb : Axis b b := Or.inr (Or.inl rfl)
  have nb : Axis b (-b) := Or.inr (Or.inr rfl)
  unfold InH Arm at h
  rcases h with e | (e | e | e | e) | e | e | e | e <;> rw [e]
  · exact ⟨0, 0, za, zb, zero_add _⟩
  · exact ⟨a, 0, pa, zb, add_zero _⟩
  · exact ⟨-a, 0, na, zb, add_zero _⟩
  · exact ⟨0, b, za, pb, zero_add _⟩
  · exact ⟨0, -b, za, nb, zero_add _⟩
  · exact ⟨a, b, pa, pb, rfl⟩
  · exact ⟨a, -b, pa, nb, by abel⟩
  · exact ⟨-a, b, na, pb, rfl⟩
  · exact ⟨-a, -b, na, nb, by abel⟩

lemma join_axes (hu : Axis a u) (hv : Axis b v) : InH a b (u+v) := by
  rcases hu with e | e | e <;> rcases hv with f | f | f <;>
    rw [e, f] <;> simp [InH, Arm, sub_eq_add_neg]

lemma axis_add (ht : a+a+a = 0) (hu : Axis a u) (hv : Axis a v) :
    Axis a (u+v) := by
  have hp : a+a = -a := eq_neg_of_add_eq_zero_left ht
  have hn : -a + -a = a := neg_pair ht
  rcases hu with e | e | e <;> rcases hv with f | f | f <;>
    rw [e, f] <;> simp [Axis, hp, hn]

lemma axis_neg (hu : Axis a u) : Axis a (-u) := by
  rcases hu with e | e | e <;> rw [e] <;> simp [Axis]

lemma hadd (pl : Plane a b) (hu : InH a b u) (hv : InH a b v) :
    InH a b (u+v) := by
  obtain ⟨x, y, hx, hy, e⟩ := axes hu
  obtain ⟨r, s, hr, hs, f⟩ := axes hv
  rw [← e, ← f, show x+y+(r+s) = x+r+(y+s) by abel]
  exact join_axes (axis_add pl.a3 hx hr) (axis_add pl.b3 hy hs)

lemma hneg (hu : InH a b u) : InH a b (-u) := by
  obtain ⟨x, y, hx, hy, e⟩ := axes hu
  rw [← e, show -(x+y) = -x + -y by abel]
  exact join_axes (axis_neg hx) (axis_neg hy)

lemma hsub (pl : Plane a b) (hu : InH a b u) (hv : InH a b v) :
    InH a b (u-v) := by
  rw [sub_eq_add_neg]
  exact hadd pl hu (hneg hv)

end AbelianFour.Fibre
