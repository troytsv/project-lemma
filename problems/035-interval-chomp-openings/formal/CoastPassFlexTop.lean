import CoastPassFlexLow
namespace Screen.DuoPass
open Interval Layers Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y b r t : Nat} {P Q : Board}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000


open Y.Jump
namespace Flex
variable (s : Bounds a c k n) (il : 4≤i) (ev : i%2=0) (ij : i<j) (u : j<n) (o : j%2=1)
include s il ev ij u o

theorem onX (xb : 4*a<x) (xu : x≤4*a+n) (p : puncture a c i j x) :
    Loss a c off (duo a c (puncture a c i j) x (3*a+n+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f :=punctureRoom s il ij u
  rw [swapped]
  have xi := (punctureEq s il ij u (by omega)).mp p
  let R:=duo a c (puncture a c i j) (3*a+n+i) x
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+n+i ∧ z≠3*a+j ∧ z≠x ∧ z≠4*a+i ∧ z<4*a+j := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  have d : puncture a c i j (3*a+n+i) := by rw [punctureEq s il ij u (by omega)];omega
  have debt : pop (CrestPass.hole a R) 1 (a+1)%2=0 :=
    oddPlus (by omega) (by omega) d xb (by rw [punctureDebt s il ij u]) c
  refine xMatch (P:=R) s (CrestPass.kept s.toSize f (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ debt ?_
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega),q _ (by omega)];omega
  · intro z p;by_cases w : z≤4*a
    · exact .inl w
    rw [q _ (by omega)] at p;omega
  · have r:=popDrop (Q:=R) (by omega : 4*a+1≤x) (by omega : x<4*a+n+1) p (by
      intro z l u';rw [q _ (by omega),punctureEq s il ij u (by omega)];omega)
    rw [holeCount (puncture a c i j) (by omega : 4*a+1≤4*a+j) (by omega) (by omega : 4*a+1≤4*a+i)
      (by intro z l u';rw [punctureEq s il ij u (by omega)];omega)] at r
    split at r <;> omega
  apply maxTwo (i:=n+i) (j:=n+i)
  intro z l u p;unfold CrestPass.hole at p;rw [q _ (by omega)] at p;omega

omit ev in
theorem onY (xb : 4*a+n<x) (p : puncture a c i j x) :
    Loss a c off (duo a c (puncture a c i j) x (3*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f :=punctureRoom s il ij u
  have xi := (punctureEq s il ij u (by omega)).mp p
  let R:=duo a c (puncture a c i j) x (3*a+1)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+1 ∧ z≠3*a+j ∧ z≠x ∧
      (z≤4*a ∨ 4*a+k+j<z ∧ z<5*a) := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  refine Y.Jump.light s (Y.Jump.base s) (j:=j) (P:=R) (CrestPass.kept s.toSize f (by omega) (by omega))
    ?_ ?_ ?_ ?_ ⟨j+1,by omega,by omega,?_⟩ ?_
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z p;by_cases w : z≤4*a
    · exact .inl w
    rw [q _ (by omega)] at p;omega
  · refine ⟨by omega,u,o,?_,?_,?_,?_,?_,?_⟩
    · rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    · intro z l u e v;rw [q _ (by omega),q _ (by omega)];omega
    · intro z l u e;rw [q _ (by omega),q _ (by omega)];omega
    intro z l u;rw [q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  have r:=popDrop (Q:=R) (by omega : 4*a+k+3≤x) (by omega : x<5*a) p (by
      intro z l u';rw [q _ (by omega),punctureEq s il ij u (by omega)];omega)
  have :=punctureOdd s il ij u o
  omega

#print axioms onX
#print axioms onY
end Flex
end
end Screen.DuoPass
