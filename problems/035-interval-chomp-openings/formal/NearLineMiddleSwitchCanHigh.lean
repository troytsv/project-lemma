import NearLineMiddleSwitchCanSpec
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
theorem Awning.wide (s : Size a c) (u : Awning a c l P)
    (d : c-2≤i) (v : i≤k a c) (o : i%2=0) (b : 2*(c-1)≤j) (r : j≤a-3) (n : i<j) :
    pair a c P (a+i) (a+j) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+j)
  have p:=u.row (a+i) (by omega) (by omega)
  have q:=u.row (a+j) (by omega) (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔ z≠a+i ∧ z≠a+j := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b t)]
  have col (z) (t : 2*a≤z) : Q z ↔ z<2*a+i ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases h:z<2*a+k a c
    · rw [u.left _ t h];omega
    exact iff_of_false (by rintro ⟨w,x⟩;have :=u.limit _ w;omega) (by omega)
  have e : above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=show above a P=a from by unfold above;rw [popfull u.row];omega
  have nc : T a Q (c-2)+1=2*a+(c-2)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega)
      (by intro z h v;rw [col _ h];omega)
  apply both p q (by omega) (by omega) (by omega)
  apply LowC.wideGood s (lowLaw s) (Table.highRule s) (common s).hall (Table.prot s) (P:=Q) (r:=l)
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,by omega,by omega,u.odd,
    fun _ _=>(col _ (by omega)).mpr (by omega),?_,
    fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),by omega,by omega,?_⟩
  · intro z p;by_cases h:2*a≤z
    · have :=(col _ h).mp p;omega
    omega
  · rw [col _ (by omega)];omega
  intro z b v e;rw [col _ (by omega),col _ (by omega)];omega


open Hinge
theorem Awning.oddB (s : Size a c) (sw : GuardedLaw a c) (u : Awning a c l P)
    (d : c-1≤i) (v : i<2*(c-1)) (o : i%2=1) :
    pair a c P (a+i) (a+(i-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(i-1))
  have p:=u.row (a+i) (by omega) (by omega)
  have q:=u.row (a+(i-1)) (by omega) (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔ z≠a+i ∧ z≠a+(i-1) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b t)]
  have col (z) (t : 2*a≤z) (r : z<3*a) : Q z ↔ z<2*a+(i-1) ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases e:z<2*a+k a c
    · rw [u.left _ t e];omega
    omega
  have center : pairs Q (a+(c-2)) (a+2*(c-1)) := by
    intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  apply both p q (by omega) (by omega) (by omega)
  refine sw (P:=Q) (r:=l) ⟨duoFrame u.toFrame (by omega) (by omega),
      by omega,u.odd,by omega,fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),
      ?_,fun _ _ _=>(row _ (by omega) (by omega)).mpr (by omega),center.even (by omega),
      fun _ _=>(col _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,
      fun z w=>by have :=u.limit z w.1.1;have :=w.1.2;unfold D at this;omega,.inl ?_⟩ (Neutral.paired s center)
  · intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega) (by omega)];omega
  · intro z b r e;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  · intro z b r e;unfold Q;rw [duoEq,duoEq]
    unfold D
    rw [u.strip z (by omega) r (by omega)]
    exact and_congr_right (fun _=>by omega)
  intro z b r;rw [col _ (by omega) r];omega

theorem Awning.high (s : Size a c) (sw : GuardedLaw a c) (u : Awning a c l P)
    (b : c-2≤i) (v : i≤a-3) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases m:2*(c-1)≤i
  · have g:=(u.wide s (i:=c-2) (by omega) (by omega) (by omega) m v (by omega)).2
    exact done g.1 g.2
  by_cases t:i%2=0
  · have g:=(u.wide s b (by omega) t (j:=k a c) (by omega) (by omega) (by omega)).1
    exact done g.1 g.2
  have g:=(u.oddB (i:=i) s sw (by omega) (by omega) (by omega)).1
  exact done g.1 g.2

#print axioms Awning.high
end
end NearPass.Index
