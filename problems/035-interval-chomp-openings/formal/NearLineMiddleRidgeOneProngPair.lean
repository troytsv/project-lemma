import NearLineMiddleRidgeOneProngGap
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Prong.tri (s : Size a c) (u : Prong a c h P) (b : 6≤h)
    (f : a+4≤x) (d : x<2*a-1) (g : x≠a+(c-3)) (p : P x) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := u.hi;have := u.even
  have ke : k a c=a+1-c := rfl
  let y := if x=a+4 then a+5 else a+4
  let t := if x<a+(c-3) then c-3 else c-2
  have e : (x=a+4 ∧ y=a+5) ∨ (x>a+4 ∧ y=a+4) := by unfold y;split <;> omega
  have j : (x<a+(c-3) ∧ t=c-3) ∨ (x≥a+(c-2) ∧ t=c-2) := by unfold t;split <;> omega
  have q := (u.low y (by omega) (by omega)).mpr (by omega)
  let Q:=duo a c P x y
  have n : above a Q+2=above a P:=duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.n
  have l : U a P t+1=a+t-a:=cutCount (x:=a+h) (by omega) (by omega)
    (fun _ h r=>u.low _ h (by omega))
  refine done (survives q (by omega) (by omega)) (Tri.good (P:=Q) (h:=t) s
    ⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,fun _ l r=>
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((u.low _ l (by omega)).mpr (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((u.high _ (by omega) (by omega)).mpr (by omega)),?_,?_,by omega,?_,?_⟩)
  · intro z l r p;have:=(u.high _ (by omega) (by omega)).mp p.1.1;omega
  · let z:=if x=a+k a c+3 then a+k a c+4 else a+k a c+3
    have q : a+k a c+3≤z ∧ z≤a+k a c+4 ∧ x≠z := by unfold z;split <;> omega
    exact ⟨z,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
       ((u.high _ (by omega) (by omega)).mpr (by omega))⟩
  · rcases j with ⟨a',b'⟩|⟨a',b'⟩
    · have v : U a Q t+2=U a P t:=duoCount p q (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) c
      omega
    have v : U a Q t+1=U a P t:=popDrop (x:=y) (by omega) (by omega) q
      (by intro z l r;unfold Q;rw [duoBefore (by omega) (by omega)];simp [show z≠x by omega])
    omega
  intro z l;unfold Q;rw [duoEq,u.tail _ l];unfold D;omega

#print axioms Prong.tri
end
end NearPass.Index
