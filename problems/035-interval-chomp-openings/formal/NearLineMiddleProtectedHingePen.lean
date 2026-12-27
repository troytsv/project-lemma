import NearLineMiddleProtectedHingePrev
import NearLineMiddlePassOrigin
import NearLineMiddleProtectedTwoClose
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor.Pen Two LowC

theorem lineCount (s : Size a c) (h : l<b) (_k' : b≤a)
    (right : ∀ z,2*a≤z → (P z ↔ z<2*a+b ∧ z≠2*a+l)) :
    T a P i + (if l<min i b then 1 else 0) = min i b := by
  have := s.width;have := s.offset
  unfold T
  rw [Gap.add _ (j:=2*a+min i b) (by omega) (by omega),
    pop0 (l:=2*a+min i b) (by intro z h v p;have := (right z (by omega)).mp p;omega)]
  split
  · have g : pop P (2*a) (2*a+min i b)+1=2*a+min i b-2*a :=
      cutCount (x:=2*a+l) (by omega) (by omega) (by intro z h v;rw [right _ h];omega)
    omega
  rw [popfull (by intro z h v;rw [right _ h];omega)];omega

theorem Prev.ret (s : Size a c) (u : Prev a c l t P) :
    Ret a c l (c-4) (duo a c P (2*a-1) (2*a+(t-1))) := by
  have := s.width;have := s.offset;have := s.even;have := u.lt;have := u.low;have := u.odd
  have := u.start;have := u.top;have := u.parity
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (2*a+(t-1))
  have low (z : Nat) (h : a≤z) (v : z<a+(c-2)) : Q z := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row i (by omega))
  have right : ∀ z,2*a≤z → (Q z ↔ z<2*a+(t-1) ∧ z≠2*a+l) := by
    intro z h;unfold Q;rw [duoEq,u.right _ h];unfold D;omega
  have n : above a Q=above a (cut a c P (2*a-1)) := cPop (by omega) (by omega)
  have q : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) ((u.full _ (by omega) (by omega)).mpr (by omega))
  have := u.even
  change Ret a c l (c-4) Q
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,u.odd,by omega,by omega,by omega,
    fun j=>j.1.2 (.inl rfl),low _ (by omega) (by omega),(right _ (by omega)).mpr (by omega),
    low _ (by omega) (by omega),?_,?_,?_,?_,?_,?_⟩
  · intro z p;by_cases h : z<2*a
    · omega
    have := (right _ (by omega)).mp p;omega
  · intro z h v e;exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · unfold U;rw [popfull (by intro z h v;exact low _ h (by omega))];omega
  · have v : H a c Q (c-4)=1 := by
      apply popSingle (x:=2*a-3) (by omega) (by omega)
      · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
          ((u.full _ (by omega) (by omega)).mpr (by omega))
      intro z h v p;have := (u.full z (by omega) v).mp p.1.1;have := p.1.2;unfold D at this;omega
    rw [v]
  · intro i h v e
    have z := lineCount (i:=i) s (by omega) (by omega) right
    split at z <;> refine ⟨by omega,by omega,(right _ (by omega)).mpr (by omega),
      (right _ (by omega)).mpr (by omega),by omega,by omega⟩
  · unfold F;rw [pop0 (by intro z h v p;have := (right _ (by omega)).mp p;omega)]
  intro i q j x r;have := (right _ (by omega)).mp r.2;omega

#print axioms Prev.ret
end
end NearPass.Hinge
