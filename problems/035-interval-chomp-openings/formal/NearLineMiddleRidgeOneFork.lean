import NearLineMiddleRidgeOneTriGood
import NearLineMiddleAnchorPenRet
import NearLineMiddleAnchorPenGap
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Prong (a c h : Nat) (P : Board) extends Frame a c P where
  lo : 4≤h
  hi : h≤c-4
  even : h%2=0
  low : ∀ z,a≤z → z<a+(c-2) → (P z ↔ z≠a+h)
  high : ∀ z,a+k a c<z → z<2*a → (P z ↔ z≠2*a-2)
  n : above a P%2=0
  tail : ∀ z,2*a≤z → (P z ↔ z<2*a+h ∧ z≠2*a+1 ∧ z≠2*a+2)

theorem doubleCount (r : ∀ z,2*a≤z → (P z ↔ z<2*a+h ∧ z≠2*a+1 ∧ z≠2*a+2))
    (l : 3≤h) (d : 0<i) : T a P i+2=max (min h i) 3 := by
  unfold T
  by_cases g : i≤3
  · rw [popSingle (x:=2*a) (by omega) (by omega) ((r _ (by omega)).mpr (by omega))
      (by intro z h l p;have := (r _ h).mp p;omega)];omega
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),Gap.add _ (l:=2*a+3) (j:=2*a+min h i) (by omega) (by omega),
    popSingle (x:=2*a) (l:=2*a) (r:=2*a+3) (by omega) (by omega) ((r _ (by omega)).mpr (by omega))
      (by intro z h l p;have := (r _ h).mp p;omega),
    popfull (l:=2*a+3) (by intro z h l;rw [r _ (by omega)];omega),
    pop0 (l:=2*a+min h i) (by intro z h l;rw [r _ (by omega)];omega)]
  omega

theorem Prong.last (s : Size a c) (u : Prong a c h P) : ¬Loss a c off (cut a c P (2*a-1)) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.hi;have := u.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (2*a+(h-1))
  have low (z : Nat) (b : a≤z) (v : z<a+2) : Q z :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.low _ b (by omega)).mpr (by omega))
  have right : ∀ z,2*a≤z → (Q z ↔ z<2*a+(h-1) ∧ z≠2*a+1 ∧ z≠2*a+2) := by
    intro z b;unfold Q;rw [duoEq,u.tail _ b];unfold D;omega
  have n : above a Q=above a (cut a c P (2*a-1)) := cPop (by omega) (by omega)
  have q : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) ((u.high _ (by omega) (by omega)).mpr (by omega))
  have := u.n
  refine done (survives ((u.tail (2*a+(h-1)) (by omega)).mpr (by omega)) (by omega) (by omega))
    (Anchor.Pen.ret s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
      (P:=Q) (b:=1) (w:=2) ⟨duoFrame u.toFrame (by omega) (by omega),?_,rfl,by omega,by omega,by omega,
      fun j=>j.1.2 (.inl rfl),low _ (by omega) (by omega),(right _ (by omega)).mpr (by omega),
      low _ (by omega) (by omega),by intro z l r;omega,?_,?_,?_,?_,?_⟩)
  · intro z p;by_cases l : z<2*a
    · omega
    have := (right _ (by omega)).mp p;omega
  · unfold U;rw [popfull low];omega
  · unfold H;rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),popfull (r:=2*a-2)
      (by intro z l r;unfold Q;rw [duoBefore (by omega) (by omega),u.high _ (by omega) (by omega)];omega),
      pop0 (l:=2*a-2) (by intro z l r;unfold Q;rw [duoBefore (by omega) (by omega),u.high _ (by omega) r];omega)]
    omega
  · intro i l v e;have := doubleCount right (by omega) l
    refine ⟨by omega,by omega,(right _ (by omega)).mpr (by omega),
      (right _ (by omega)).mpr (by omega),by omega,by omega⟩
  · unfold F;rw [pop0 (by intro z l v p;have := (right _ (by omega)).mp p;omega)]
  intro i q j x r;have := (right _ (by omega)).mp r.2;omega

#print axioms Prong.last
end
end NearPass.Index
