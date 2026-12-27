import WBayTape
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

variable {d : Ink}

theorem Spot.bound (f : Spot a p n g u i d) (s : Size a p n g) :
    i<n+2*(g-3)+9+3*p ∧ arena a p n g d.x := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  cases f <;> simp only [arena] <;> omega

theorem Spot.classes (f : Spot a p n g u i d) (s : Size a p n g) :
    (middle d.d=true ↔ row p n d.x) ∧ (high d.d=true ↔ 2*a≤d.x) := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  cases f <;> simp only [row] <;> constructor <;> first
    | exact iff_of_true (by decide) (by omega)
    | exact iff_of_false (by decide) (by omega)

theorem Spot.matching (s : Size a p n g) (b : 2*a+p≤u+3) (z : u+2≤2*a+p)
    (f : Spot a p n g u i d) : matchAt (both a p u) d := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  change Fan.present (both a p u) d.x=d.live
  rw [Bool.eq_iff_iff,Fan.present_iff,board s b z,and_iff_right (Or.inr (f.bound s).2)]
  cases f <;> simp only [iff_true,decide_eq_true_eq] <;> try omega

theorem Layout.entry (f : Layout a p n g u i l) (v : d∈l) :
    ∃ j, Spot a p n g u j d ∧ i≤j := by
  induction f with
  | stop => contradiction
  | add b w ih =>
    rcases List.mem_cons.mp v with rfl|q
    · exact ⟨_,b,Nat.le_refl _⟩
    obtain ⟨r,t,s⟩ := ih q
    exact ⟨r,t,by omega⟩
end
end Current.Wide.Bay

