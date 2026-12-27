import NearLineMiddleHighABandTop
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

theorem middleLaw (s : Size a c) (hl : HighLaw a c) (hall : HallLaw a c) (sh : ShellLaw a c) :
    MiddleLaw a c := by
  have := s.offset; have := s.width; have := s.odd
  intro j Q f l r p q z e d g
  apply Mid.state s hl hall sh (j:=j)
  refine ⟨f,l,r,z,?_,?_,?_,?_,e,d,g⟩
  · intro t i w
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le i
    exact (p y (by omega)).mpr (by omega)
  · intro t i w
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show a≤t by omega)
    exact (p y (by omega)).mpr (by omega)
  · intro t i w
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le i
    exact q _ (by omega)
  have h : pop Q a (2*a)+1=2*a-a := by
    apply cutCount (x:=a+j) (by omega) (by unfold k at r; omega)
    intro t i w
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le i
    rw [p _ (by omega)]
    omega
  unfold above; omega

#print axioms middleLaw
end
end NearPass.Band
