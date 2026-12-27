import NearLineMiddleProtectedClose
import NearLineMiddleAnchorMatch
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor

structure Shift (a c t : Nat) (P : Board) : Prop extends Frame a c P where
  le : t<c-2
  ev : t%2=0
  bound : ∀ z, P z → z<2*a+t
  beginB : pairs P a (a+t)
  beginC : pairs P (2*a) (2*a+t)
  low : pop P (a+t) (a+(c-2))%2=0
  high : pop P (a+(c-2)) (2*a)%2=0
  last : pop P (2*a-2) (2*a)%2=0
  wall : pop P (a+(c-2)) (a+c)%2=0
  align : ∀ y, t<y → y<c-1 → pop P (a+t) (a+y)%2=1 → H a c P y%2=0

theorem lastTwo (s : Size a c) (l : pop P (2*a-2) (2*a)%2=0) (p : P (2*a-1)) :
    P (2*a-2) := by
  have := s.width; have := s.offset
  have e : pop P (2*a-2) (2*a-1) + bit P (2*a-1)=pop P (2*a-2) (2*a) := by
    conv => rhs; rw [show 2*a=2*a-1+1 by omega]
    rw [show 2*a-1+1-2=2*a-2 by omega,pop,ite_eq_left (by omega)]
  rw [bit1 p] at e
  obtain ⟨x,k,j,q⟩ := popPoint (show pop P (2*a-2) (2*a-1)≠0 by omega)
  exact (show x=2*a-2 by omega) ▸ q

theorem Shift.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Shift a c t P) : AFree a c P := by
  have := s.width; have := s.offset; have := u.le; have := u.ev
  have left := u.beginB.even (by omega)
  have low := u.low
  have b : U a P (c-2)%2=0 := by
    unfold U; rw [Gap.add _ (j:=a+t) (by omega) (by omega)]; omega
  apply classify s ll hl u.toFrame
  · rintro x j ⟨e,h,⟨_,i,r,mi,o⟩|⟨_,_,g,w⟩⟩
    · by_cases k : i<t
      · have p : P (a+(i-1)) := by
          rw [u.beginB _ (by omega) (by omega) (by omega),show a+(i-1)+1=a+i by omega]
          exact mi.1
        exact mi.2 _ (by omega) p
      unfold U at e
      rw [Gap.add _ (j:=a+t) (by omega) (by omega)] at e
      have := u.align x (by omega) j (by omega); omega
    have k : x<c-2 := by by_cases eq : x=c-2 <;> first | subst x; omega | omega
    have q := lastTwo s u.last w
    have n : cut a c P (2*a-1) (2*a-2) := survives q (by omega) (by omega)
    have m := dPop (a:=a) (c:=c) (l:=a+NearPass.k a c+x) (r:=2*a)
      (by omega) (by unfold NearPass.k; omega) (by omega) w
    unfold H at g
    exact popVoid (show pop (cut a c P (2*a-1)) (a+NearPass.k a c+x) (2*a)=0 by omega)
      (by unfold NearPass.k; omega) (by omega) n
  intro x _ h
  have z := h.lowOdd
  have m : ¬P (a+(c-1)) := h.middle _ (by omega) (by unfold d; omega)
  have k := u.wall
  have v : U a P (c-1)=U a P (c-2)+pop P (a+(c-2)) (a+(c-1)) :=
    Gap.add _ (by omega) (by omega)
  rw [show a+c=a+(c-1)+1 by omega,pop,ite_eq_left (by omega),bit0 m] at k
  omega

theorem Shift.restore (s : Size a c) (u : Shift a c t P)
    (l : a≤x) (j : a≤y) (bx : x<a+t ∨ 2*a≤x) (by' : y<a+t ∨ 2*a≤y)
    (b : pairs (duo a c P x y) a (a+t)) (g : pairs (duo a c P x y) (2*a) (2*a+t)) :
    Shift a c t (duo a c P x y) := by
  have := s.width; have := s.offset; have := u.le
  have same : ∀ i j, a+t≤i → j≤2*a → pop (duo a c P x y) i j=pop P i j :=
    fun _ _ _ _ => popEq fun z _ _ => duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame u.toFrame l j,u.le,u.ev,fun z h => u.bound _ h.1.1,b,g,?_,?_,?_,?_,?_⟩
  · rw [same _ _ (by omega) (by omega)]; exact u.low
  · rw [same _ _ (by omega) (by omega)]; exact u.high
  · rw [same _ _ (by omega) (by omega)]; exact u.last
  · rw [same _ _ (by omega) (by omega)]; exact u.wall
  intro i m n
  unfold H
  rw [same _ _ (by omega) (by omega),same _ _ (by unfold k; omega) (by omega)]
  exact u.align i m n

#print axioms Shift.free
end
end NearPass.Guarded
