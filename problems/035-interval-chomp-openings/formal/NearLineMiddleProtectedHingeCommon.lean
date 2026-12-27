import NearLineMiddleProtectedHingeNeutral
import NearLineMiddleProtectedHingePlain
import NearLineMiddleHingeOddHighB
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.total (s : Size a c) (u : Split a c r P) : above a P%2=1 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have g := bEven s u;unfold U at g;have := u.center
  unfold above
  rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-2)) (j:=a+2*(c-1)) (by omega) (by omega),popfull u.high]
  omega

theorem Split.partner (s : Size a c) (u : Split a c r P)
    (l : r≤i) (h : i≤k a c) (o : T a P i%2≠1) :
    r+1<i ∧ i%2=1 ∧ P (2*a+(i-1)) ∧ P (a+(i-1)) := by
  have := s.width;have := s.offset;have := u.odd
  have ke : k a c=a+1-c := rfl
  have e : i%2=1 := by
    by_cases q : i%2=0
    · exact False.elim (o (nearOdd s u (by omega) h q))
    omega
  have b : r+1<i := by
    by_cases d : i=r
    · subst i;unfold T at o;rw [popfull (by
        intro z j k;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j;exact u.cols _ (by omega))] at o;omega
    omega
  have p : P (2*a+(i-1)) := by
    have g := nearOdd (i:=i-1) s u (by omega) (by omega) (by omega)
    by_cases q : P (2*a+(i-1))
    · exact q
    unfold T at g o
    rw [show 2*a+i=2*a+(i-1)+1 by omega,pop,bit0 q] at o
    split at o <;> omega
  exact ⟨b,e,p,Hall.forced s u.toFrame p (by omega) (by omega) (by omega) (by omega)⟩

theorem Neutral.same (g : Neutral a c P)
    (e : ∀ z, a+(c-2)≤z → z<a+2*(c-1) → (Q z ↔ P z)) (f : ∀ z, Q z → P z) :
    Neutral a c Q := by
  obtain ⟨j,l,h,m,p,u,b⟩:=g
  refine ⟨j,l,h,m,?_,u.byEq (by omega) (fun z k d=>e _ (by omega) d),
    fun z k v=>b z k (f _ v)⟩
  rw [popEq (Q:=P) (fun z k d=>e _ k (by omega))]
  exact p

theorem Neutral.drop (s : Size a c) (g : Neutral a c P)
    (h : c-2≤j) (_v : j+1<2*(c-1)) (e : j%2=0)
    (p : P (a+j)) (t : P (a+j+1)) : Neutral a c (duo a c P (a+j) (a+j+1)) := by
  have := s.width;have := s.offset
  obtain ⟨z,l,r,m,f,u,b⟩:=g
  refine ⟨z,l,r,m,?_,?_,fun q h v=>b _ h v.1.1⟩
  · by_cases d : j<z
    · have n:=duoCount (a:=a) p t (by omega) (by omega : a+(c-2)≤a+j) (by omega : a+j<a+z)
        (by omega) (by omega) (by omega) c
      omega
    rw [popEq (Q:=P) (by intro z l v;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact f
  exact u.drop (by omega) (fun z h d=>duoBefore (by omega) (by omega)) (by omega)

#print axioms Split.partner
#print axioms Neutral.drop
end
end NearPass.Hinge
