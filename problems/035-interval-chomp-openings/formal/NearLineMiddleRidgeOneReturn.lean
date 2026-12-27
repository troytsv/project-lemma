import NearLineMiddleRidgeOneTrim
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Ridges (a c : Nat) (P : Board) := ∃ h,Ridge a c h P

theorem Ridge.move (s : Size a c) (u : Ridge a c h P) (p : P z)
    (l : 2*a+k a c+2≤z) (r : z<3*a-2) : Answer a c (Ridges a c) (cut a c P z) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have ke : k a c=a+1-c := rfl
  by_cases g : z<3*a-5
  · obtain ⟨x,b,d,m,q,t,j⟩ := ((u.line s).sub (i:=2*a+k a c+2) (j:=3*a-5)
      (by omega) (by omega) (by omega)).mate p l g (by omega)
    exact Anchor.again q t (by omega) (by omega) (by omega) j
      ⟨_,u.trim s b (by omega) (.inl ⟨d,rfl⟩) t⟩
  rcases u.ends s with ⟨j,d⟩|⟨j,d⟩
  · have : z≠3*a-3:=fun e=>d (e ▸ p)
    have b : P (3*a-5):=by rcases show z=3*a-5 ∨ z=3*a-4 by omega with rfl|rfl;exact p;exact j.mpr p
    exact Anchor.again b (j.mp b) (by omega) (by omega) (by omega) (by omega)
      ⟨_,u.trim s (by omega) (by omega) (.inr ⟨rfl,.inl rfl⟩) (j.mp b)⟩
  have : z≠3*a-4:=fun e=>d (e ▸ p)
  have b : P (3*a-5):=by rcases show z=3*a-5 ∨ z=3*a-3 by omega with rfl|rfl;exact p;exact j.mpr p
  exact Anchor.again b (j.mp b) (by omega) (by omega) (by omega) (by omega)
    ⟨_,u.trim s (by omega) (by omega) (.inr ⟨rfl,.inr rfl⟩) (j.mp b)⟩

def Canopies (a c : Nat) := ∀ {P},Canopy a c P → Loss a c off P

theorem Ridge.exit (s : Size a c) (cl : Canopies a c) (u : Ridge a c h P)
    (l : 3*a≤z) (p : P z) : Band.pair a c P (3*a-2) z := by
  have := s.width;have := s.offset;have := u.high _ p l
  exact both u.yes p (by omega) (by omega) (by omega) (cl (u.can s p l))

#print axioms Ridge.move
end
end NearPass.Index
