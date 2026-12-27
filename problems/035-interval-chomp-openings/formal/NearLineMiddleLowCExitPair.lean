import NearLineMiddleLowCExitHigh
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem cutBoth (s : Size a c) (b : 2*a≤z) (r : z<3*a) :
    duo a c P (2*a) (2*a+1) z ↔ P z ∧ 2*a+2≤z := by
  have := s.width;have := s.offset
  rw [duoBefore (by omega) (by omega)]
  exact and_congr_right (fun _ => by omega)

theorem cutTwo (s : Size a c) (p : P (2*a)) (q : P (2*a+1)) :
    T a (duo a c P (2*a) (2*a+1)) a+2=T a P a := by
  have := s.width;have := s.offset
  exact duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c

theorem bothN (s : Size a c) (u : above a P%2=0) :
    above a (duo a c P (2*a) (2*a+1))%2=0 := by
  have := s.width;have := s.offset
  rw [show above a (duo a c P (2*a) (2*a+1))=above a P from
    popEq (fun z _ r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact u

theorem pairByZero (s : Size a c) (tw : TwoRowsLaw a c)
    (f : Frame a c P) (b : ∀ z, P z → z<3*a) (p : P (2*a)) (q : P (2*a+1))
    (n : above a P%2=0) (e : T a P a%2=0)
    (ok : Two.Valid a c (duo a c P (2*a) (2*a+1))) (l : 2*a≤x) (px : P x) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset
  have g := b x px
  obtain ⟨y,h,r,t,d,k'⟩ : ∃ y, 2*a≤y ∧ y<3*a ∧ P y ∧ y≠x ∧ (x=2*a ∧ y=2*a+1 ∨ y=2*a) := by
    by_cases j : x=2*a
    · exact ⟨_,by omega,by omega,q,by omega⟩
    exact ⟨_,by omega,by omega,p,by omega⟩
  let Q := duo a c P x y
  have u : P a := Hall.forced (i:=0) s f p (by omega) (by omega) (by omega) (by unfold k;omega)
  have t' : Rows a c Q := ⟨duoFrame f (by omega) (by omega),fun z t => b _ t.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u,
    by intro t;unfold Q duo cut D at t;omega⟩
  refine done (survives t d (by omega)) ((tw t').mpr ?_)
  rcases k' with ⟨rfl,rfl⟩|rfl
  · exact ok
  by_cases j : x=2*a+1
  · unfold Q;rw [j,swapped];exact ok
  have n' : above a Q=above a P :=
    popEq (fun z _ r => duoSame (by omega) (by omega) (by omega) (by omega))
  have e' : T a Q a+2=T a P a := duoCount px t (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  refine Two.oddMin (P:=Q) (b:=1) (by omega) (by omega)
    ⟨⟨by unfold k;omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr q⟩,?_⟩ rfl
  intro i w
  by_cases m : i=0
  · subst i;exact False.elim (t'.gap w.2)
  omega

#print axioms pairByZero

end
end NearPass.LowC
