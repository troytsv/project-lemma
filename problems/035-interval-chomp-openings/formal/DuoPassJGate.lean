import DuoPassGap
import DuoPassJGateBasic
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open FifthHigh
theorem gate (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1)
    (l : j+2≤x) (v : x<m) (e : x%2=1) :
    Loss a c off (duo a c (puncture a c i j) (3*a+2) (3*a+k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  have f :=punctureRoom s il ij u
  let R:=duo a c (puncture a c i j) (3*a+2) (3*a+k+x)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+2 ∧ z≠3*a+j ∧ z≠3*a+k+x ∧
      (z≤4*a+1 ∨ (4*a+k+j<z ∧ z<4*a+k+x)) := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  change Loss a c off R
  apply GapPass.tower (b:=2) s (fun {_}=>FifthHigh.paired s)
  refine ⟨kept s.toSize f (by omega) (by omega),by omega,?_,?_,by intro;omega,?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  · intro z l p;rw [q _ (by omega)] at p;omega
  · have p : puncture a c i j (3*a+2) := by rw [punctureEq s il ij u (by omega)];omega
    have t : cut a c (puncture a c i j) (3*a+2) (3*a+k+x) := by
      unfold cut;rw [punctureEq s il ij u (by omega)];unfold D;omega
    unfold hs R duo
    rw [←Narrow.toggle (by omega) (by omega) t c,←Narrow.toggle (by omega) (by omega) p c,
      punctureDebt s il ij u]
  unfold ys
  rw [Gap.add _ (j:=4*a+k+j+1) (by omega) (by omega),pop0 (by
        intro z b v;rw [q _ (by omega)];omega),Gap.add _ (j:=4*a+k+x) (by omega) (by omega),
      popfull (by intro z b v;rw [q _ (by omega)];omega),
      pop0 (by intro z b v;rw [q _ (by omega)];omega)]
  omega

theorem gateLast (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j+1=m) :
    Loss a c off (duo a c (puncture a c i j) (3*a+2) (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  have f :=punctureRoom s il ij (by omega : j<m)
  let R:=duo a c (puncture a c i j) (3*a+2) (4*a)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+2 ∧ z≠3*a+j ∧ z≠4*a ∧
      (z≤4*a+1 ∨ z=4*a+k+m) := by
    unfold R;rw [duo_eq,punctureEq s il ij (by omega) l];unfold Gone D;omega
  change Loss a c off R
  apply runOdd s (even s (Cycle.noY s))
  refine ⟨kept s.toSize f (by omega) (by omega),?_,?_,?_,?_,?_,.inr ⟨m,by omega,by omega,s.e,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z p;by_cases b : 2*a≤z
    · rw [q _ b] at p;omega
    omega
  · rw [q _ (by omega)];omega
  · intro z l v;rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z l u e w;rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u e w;rw [q _ (by omega),q _ (by omega)];omega
  · have d :=popDrop (Q:=R) (P:=fun z=>z≠4*a) (x:=3*a+j)
      (by omega : 3*a+3≤3*a+j) (by omega : 3*a+j<4*a+1) (by omega)
      (by intro z l v;rw [q _ (by omega)];omega)
    have w :=popDrop (Q:=fun z=>z≠4*a) (P:=fun _=>True) (x:=4*a)
      (by omega : 3*a+3≤4*a) (by omega : 4*a<4*a+1) trivial (by intro z l v;simp)
    rw [popfull (P:=fun _=>True) (by intro _ _ _;trivial)] at w
    have :=s.odd;unfold block;omega
  rw [popSingle (x:=4*a+k+m) (by omega) (by omega) (by rw [q _ (by omega)];omega)
      (by intro z l v p;rw [q _ (by omega)] at p;omega)]

theorem gapTwo (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1) :
    Loss a c off (duo a c (puncture a c i j) (3*a+2) (gapMove a m i j (3*a+2))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  by_cases h : j=m-1
  · rw [show gapMove a m i j (3*a+2)=4*a by unfold gapMove;repeat' split <;> try omega]
    exact gateLast s il ij (by omega)
  rw [show gapMove a m i j (3*a+2)=3*a+k+(m-1) by unfold gapMove;repeat' split <;> try omega]
  exact gate s il ij u o (by omega) (by omega) (by omega)
#print axioms gapTwo

end
end Screen.DuoPass.Y.Jump

