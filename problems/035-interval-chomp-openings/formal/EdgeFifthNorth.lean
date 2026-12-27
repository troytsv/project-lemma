import EdgeFifthNOne
import EdgeFifthNOpen
import EdgeFifthNClose
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem north (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ (z≠k+m-1 ∨ P (4*a))))
    (t : ∀ z, P z → z≤4*a) (j : Nat) (l : 2≤j) (u : j≤m) :
    ∃ y, cut a c P (2*a+k+j) y ∧
      (∀ z, 4*a+k+2≤z → z<5*a-1 → D a c (2*a+k+j) z ∨ D a c y z) ∧
      Loss a c off (Interval.duo a c P (2*a+k+j) y) := by
  have := s.sum; have := s.offset; have := s.l;have :=s.w
  by_cases e : j=m
  · subst j
    by_cases d : P (4*a)
    · have g := nClose s f q t d
      exact ⟨_,g.2.1,by intro z a b;unfold D;omega,g.2.2⟩
    have g := nOpen s f q t d
    exact ⟨_,g.2.1,by intro z a b;unfold D;omega,g.2.2⟩
  have g:=nOne s f q t l (by omega)
  exact ⟨_,g.2.1,by intro z a b;unfold D;omega,g.2.2⟩
#print axioms north
end
end Screen.DuoPass.EdgeFifth
