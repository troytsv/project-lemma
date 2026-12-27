import NearLineMiddleProtectedSmall
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem pairWithP (s : Size a c) (pl : ProtectedLaw a c) (u : Shield a c j l P)
    (hi : i<a) (p : P (a+i)) (neq : i≠c-2) (pen : i≠a-2)
    (alt : i<c-2 → l<i ∧ i%2=1 ∧ T a P i%2=0) :
    Loss a c off (duo a c P (a+i) (a+(c-2))) := by
  have := s.width; have := s.offset; have := s.even; have := u.start; have := u.stop
  have := u.le;have := u.even
  let Q := duo a c P (a+i) (a+(c-2))
  have row : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+j ∧ z≠a+i ∧ z≠a+(c-2)) := by
    intro z l h; unfold Q;rw [duoBefore (by omega) (by omega),u.line l h]
  have cols : ∀ z, 2*a≤z → (Q z ↔ P z ∧ z<2*a+min i (c-2)) := by
    intro z l; unfold Q;rw [duoEq]; apply and_congr_right;intro p;have := u.bound z p;unfold D;omega
  have bd : ∀ z, Q z → z<2*a+(c-2) := by
    intro z p; by_cases m : 2*a≤z
    · have := ((cols z m).mp p).2;omega
    omega
  have le : l≤min i (c-2) := by
    by_cases low : i<c-2
    · have := (alt low).1;omega
    omega
  refine pl.even (P:=Q) (duoFrame u.toFrame (by omega) (by omega)) bd u.pos u.le u.even
    (fun x v => (cols _ (by omega)).mpr ⟨u.before v,by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro p;have q := (cols _ (by omega)).mp p
    exact ((u.short _ (by omega)).mp q.1).1 rfl
  · have e : T a Q a=T a P (min i (c-2)) := by
      unfold T
      rw [Gap.add _ (j:=2*a+min i (c-2)) (by omega) (by omega),pop0 (l:=2*a+min i (c-2))
        (by intro z d h p;have := ((cols _ (by omega)).mp p).2;omega),Nat.add_zero]
      exact popEq (by intro z d h;rw [cols _ d];exact and_iff_left h)
    rw [e];by_cases m : i<c-2
    · rw [show min i (c-2)=i by omega];exact (alt m).2.2
    rw [show min i (c-2)=c-2 by omega];exact (u.parity s).1
  · have v := duoCount (a:=a) p (u.low (i:=c-2) (by omega) (by omega)) (by omega) (l:=a) (r:=2*a)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := u.total s;unfold Q above at *;omega
  · intro _;exact (row _ (by omega) (by omega)).mpr (by omega)
  refine ⟨fun z=>z-1,?_⟩
  intro x b d q o
  dsimp only
  have ne : i≠x-1 := by
    by_cases k : i<c-2
    · have := (alt k).2.1;omega
    omega
  exact ⟨by omega,by omega,by omega,(row _ (by omega) (by omega)).mpr (by omega),
    by intro y b d q o;omega⟩

#print axioms pairWithP
end
end NearPass.Guarded.Shield
