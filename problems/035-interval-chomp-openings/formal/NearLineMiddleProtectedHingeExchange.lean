import NearLineMiddleProtectedHingeSingle
import NearLineMiddleProtectedHingeSplitSpec
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Panel.exchange (s : Size a c) (u : Panel a c l w t P)
    (b : c-2≤i) (v : i<t) (e : i%2=0) : Split a c l (duo a c P (a+i) (3*a+w)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pair;have := u.near;have := u.below;have := u.lt;have := u.odd
  have := u.span;have := u.lo;have := u.rem
  have km : k a c=a+1-c := rfl
  let Q := duo a c P (a+i) (3*a+w)
  have cq (z : Nat) (h : 2*a≤z) (r : z<3*a) : Q z ↔ z<2*a+i ∧ z≠2*a+l := by
    unfold Q;rw [duoEq,u.right _ h r];unfold D;omega
  have low (z : Nat) (h : a≤z) (r : z<a+(c-2)) : Q z := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low _ (by omega))
  have high (z : Nat) (h : a+2*(c-1)≤z) (r : z<2*a) : Q z := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.post _ (by omega) (by omega))
  have line (z : Nat) (h : 3*a≤z) (q : Q z) : 3*a+(w+2)≤z ∧ z<3*a+(l-1) := by
    have := u.fourth _ h q.1.1;have := q.2;unfold D at this;omega
  change Split a c l Q
  refine ⟨duoFrame u.toFrame (by omega) (by omega),by omega,u.rem,u.lt,
    fun j h=>low _ (by omega) (by omega),?_,high,?_,fun j h=>(cq _ (by omega) (by omega)).mpr (by omega),
    fun p=>by have := (cq _ (by omega) (by omega)).mp p;omega,?_,?_,?_,.inl ?_⟩
  · intro z h r p;exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · have n : above a Q=above a (cut a c P (a+i)) := cPop (by omega) (by omega)
    have j : above a (cut a c P (a+i))+1=above a P :=
      dPop (by omega) (by omega) (by omega) (u.start _ v)
    have := u.even
    unfold above at n j; have E := u.even;unfold above at E
    rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),
      Gap.add _ (l:=a+(c-2)) (j:=a+2*(c-1)) (by omega) (by omega),
      popfull low,popfull high] at n
    change pop Q (a+(c-2)) (a+2*(c-1))%2=0;omega
  · intro z h r p;rw [cq _ (by omega) (by omega),cq _ (by omega) (by omega)];omega
  · intro z h r p
    by_cases d : z<3*a+(w+2)
    · exact iff_of_false (fun q=>by have := line _ h q;omega)
        (fun q=>by have := line _ (by omega) q;omega)
    have eq (x : Nat) (m : z≤x) (n : x<3*a+(l-1)) : Q x ↔ P x := by
      unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega)
    rw [eq z (by omega) (by omega),eq (z+1) (by omega) (by omega)];exact u.aligned _ (by omega) r (by omega)
  · intro z q;by_cases h : z<3*a
    · omega
    exact (line _ (by omega) q).2
  intro z h r q;have := (cq _ (by omega) r).mp q;omega

#print axioms Panel.exchange
end
end NearPass.Hinge
