import DuoPassJBridge
import DuoPassJGate
import CoastPassFlex
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem center (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1) (e : i%2=0) :
    ¬goodAt a c off (puncture a c i j) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  have f:=punctureRoom s il ij u
  rintro ⟨p,h⟩
  have d : cut a c (puncture a c i j) (4*a) (3*a+(m+1)) := by
    unfold cut;rw [punctureEq s il ij u (by omega)];unfold D;omega
  apply (recursion.mp h).2
  refine ⟨_,d,?_⟩
  let R:=duo a c (puncture a c i j) (4*a) (3*a+(m+1))
  have q (z) (b : 2*a≤z) : R z ↔ z≠3*a+j ∧ z≠3*a+(m+1) ∧
      (z<4*a ∨ (4*a+1≤z ∧ z<4*a+j ∧ z≠4*a+i)) := by
    unfold R;rw [duo_eq,punctureEq s il ij u b];unfold Gone D;omega
  have g : Narrow.Bridge a m i j (j-1) R := by
    refine ⟨il,ij,e,by omega,u,o,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · intro z l;rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    · intro z l b d;rw [q _ (by omega),q _ (by omega)];omega
    · intro z l b;rw [q _ (by omega)];omega
    · intro z;rw [q _ (by omega)];omega
    unfold R duo
    rw [←Narrow.toggle (by omega) (by omega) d c,←Narrow.toggle (by omega) (by omega) p c,
      punctureDebt s il ij u]
  exact g.loss s (kept s.toSize f (by omega) (by omega))

theorem oddHigh (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1)
    (l : j+2≤x) (v : x<m) (e : x%2=1) :
    ¬goodAt a c off (puncture a c i j) (3*a+k+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  rintro ⟨p,h⟩
  have w:=gate s il ij u o l v e
  rw [swapped] at w
  exact (recursion.mp h).2 ⟨3*a+2,⟨by rw [punctureEq s il ij u (by omega)];omega,by unfold D;omega⟩,w⟩

theorem endCut (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1) :
    ¬goodAt a c off (puncture a c i j) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  let P:=puncture a c i j
  have f :=punctureRoom s il ij u
  have py : P (4*a+k+m) := by unfold P;rw [punctureEq s il ij u (by omega)];omega
  rintro ⟨p,h⟩
  apply (recursion.mp h).2
  refine ⟨4*a+k+m,⟨py,by unfold D;omega⟩,?_⟩
  let R:=duo a c P (3*a+1) (4*a+k+m)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+1 ∧ z≠3*a+j ∧ (z≤4*a ∨ (4*a+k+j<z ∧ z<4*a+k+m)) := by
    unfold R P;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  have frame : Frame a k m j R := by
    refine ⟨by omega,u,o,?_,?_,?_,?_,?_,?_⟩
    · rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    · rw [q _ (by omega)];omega
    · intro z l u e v;rw [q _ (by omega),q _ (by omega)];omega
    · intro z l u e;rw [q _ (by omega),q _ (by omega)];omega
    intro z l u;rw [q _ (by omega)];omega
  change Loss a c off R
  refine light s (base s) (kept s.toSize f (by omega) (by omega)) ?_ ?_ ?_ frame
    ⟨m,by omega,by omega,?_⟩ ?_
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z p
    by_cases b : 2*a≤z
    · rw [q _ b] at p;omega
    omega
  · intro z l b;rw [q _ (by omega)];omega
  rw [Gap.add R (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (by intro z l u;rw [q _ (by omega)];omega),
      Gap.add R (j:=4*a+k+m) (by omega) (by omega),
      popfull (by intro z l u;rw [q _ (by omega)];omega),
      pop0 (by intro z l u;rw [q _ (by omega)];omega)]
  omega
#print axioms center
#print axioms endCut

end
end Screen.DuoPass.Y.Jump

