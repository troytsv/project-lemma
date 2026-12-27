import NearLineMiddlePassIndexCover
import NearLineMiddleProtectedHingePlain
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Hinge

theorem Cover.free (s : Size a c) (u : Cover a c P) : AFree a c P := by
  have := s.width;have := s.offset;have := s.even
  refine LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame (u.row _ (by omega) (by omega))
    (fun _=>u.row _ (by omega) (by omega)) ?_
  unfold U;rw [popfull (fun _ h v=>u.row _ h (by omega))];omega

theorem Cover.small (s : Size a c) (u : Cover a c P) (b : i<c-2)
    (d : i=0 ∨ i=1 ∨ i%2=0) : ¬goodAt a c off P (a+i) := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  have n : U a P (c-2)%2=0 := by unfold U;rw [popfull (fun _ h v=>u.row _ h (by omega))];omega
  have last :=u.row (2*a-1) (by omega) (by omega)
  intro p
  refine LowC.hitLow s (lowLaw s) u.toFrame n (by omega) (Guarded.lastH s last) last b p.1
    (u.row _ (by omega) (by omega)) ((u.left _ (by omega) (by omega)).mpr (by omega)) ?_ p.2
  by_cases j : i≤1
  · unfold T;rw [popfull (by intro z h v;exact (u.left _ h (by omega)).mpr (by omega))];omega
  have n : T a P i+1=2*a+i-2*a :=
    cutCount (x:=2*a+1) (by omega) (by omega) (fun _ h v=>u.left _ h (by omega))
  omega

theorem Cover.highB (s : Size a c) (u : Cover a c P) (b : a+(c-2)≤x) (h : x<2*a-2) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let y := if x=a+(c-2) then a+k a c else a+(c-2)
  have d : x=a+(c-2) ∧ y=a+k a c ∨ x>a+(c-2) ∧ y=a+(c-2) := by unfold y;split <;> omega
  let Q := duo a c P x y
  intro p
  have q := u.row y (by omega) (by omega)
  have n : above a Q+2=above a P := duoCount p.1 q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have t : above a P=a := by unfold above;rw [popfull u.row];omega
  have eq (z : Nat) (l : 2*a≤z) : Q z ↔ z<2*a+(c-2) ∧ z≠2*a+1 := by
    unfold Q;rw [duoEq]
    by_cases f : z<2*a+k a c
    · rw [u.left _ l f];unfold D;omega
    exact iff_of_false (fun q=>by
      by_cases j : z<3*a
      · unfold D at q;omega
      have := u.high z q.1 (by omega);unfold D at q;omega) (by omega)
  have low (z : Nat) (l : a≤z) (v : z<a+(c-2)) : Q z :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ l (by omega))
  refine done (survives q (by omega) (by omega)) (plainLaw s (lowLaw s) (Table.highRule s)
    (P:=Q) (r:=1) ⟨duoFrame u.toFrame (by omega) (by omega),by omega,rfl,by omega,
      fun _ _=>low _ (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega) (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega) (by omega)),
      by omega,fun _ _=>(eq _ (by omega)).mpr (by omega),
      fun q=>by have := (eq _ (by omega)).mp q;omega,?_,?_⟩) p.2
  · intro z l r m;exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · intro z l r m;rw [eq _ (by omega),eq _ (by omega)];omega
  intro z q;by_cases j : z<2*a
  · omega
  have := (eq _ (by omega)).mp q;omega

#print axioms Cover.free
#print axioms Cover.small
#print axioms Cover.highB
end
end NearPass.Index
