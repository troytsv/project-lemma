import CoastPassShiftGuard
import CoastPassHeightPlay
import GapPassGap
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


theorem high (lb : i<b) (ub : b<n) (eb : b%2=1) (ne : b≠j) (near : max b j = n-1) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (4*a-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f :=punctureRoom s il ij u
  let y:=4*a-1
  let R:=duo a c (puncture a c i j) (3*a+b) y
  have yh : y=4*a-1:=rfl
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+b ∧ z≠3*a+j ∧ z≠4*a-1 ∧ z≠4*a+i ∧ z<4*a+min b j := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  have p : puncture a c i j (3*a+b) := by rw [punctureEq s il ij u (by omega)];omega
  have t : cut a c (puncture a c i j) (3*a+b) y := by
    unfold cut;rw [punctureEq s il ij u (by omega)];unfold D;omega
  have debt : pop (CrestPass.hole a R) 1 (a+1)%2=1 := by
    unfold R duo
    rw [←toggle (by omega) (by omega) t c,←toggle (by omega) (by omega) p c,
      punctureDebt s il ij u]
  change Loss a c off R
  apply Shift.loss (P:=R) (i:=i) (j:=min b j) (t:=min b j - 1) s (fun v f=>Shift.guard s v f) _
    (CrestPass.kept s.toSize f (by omega) (by omega))
  refine ⟨il,by omega,ev,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,debt⟩
  · intro z l;rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z l u e;rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  intro z;rw [q _ (by omega)];omega

theorem wide (lb : i<b) (ub : b<n) (eb : b%2=1) (ne : b≠j) (far : max b j < n-1) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (4*a-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f :=punctureRoom s il ij u
  let y:=4*a-2
  let R:=duo a c (puncture a c i j) (3*a+b) y
  have yh : y=4*a-2:=rfl
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+b ∧ z≠3*a+j ∧ z≠4*a-2 ∧ z≠4*a+i ∧
      (z<4*a+min b j ∨ (4*a+k+max b j<z ∧ z<5*a-2)) := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  have p : puncture a c i j (3*a+b) := by rw [punctureEq s il ij u (by omega)];omega
  have t : cut a c (puncture a c i j) (3*a+b) y := by
    unfold cut;rw [punctureEq s il ij u (by omega)];unfold D;omega
  have debt : pop (CrestPass.hole a R) 1 (a+1)%2=1 := by
    unfold R duo
    rw [←toggle (by omega) (by omega) t c,←toggle (by omega) (by omega) p c,
      punctureDebt s il ij u]
  change Loss a c off R
  apply GapPass.height (b:=min b j) s (fun {_}=>FifthHigh.paired s)
  refine ⟨CrestPass.kept s.toSize f (by omega) (by omega),by omega,?_,?_,?_,?_,?_,?_,?_,?_,debt,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro;constructor <;> rw [q _ (by omega)] <;> omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega),q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [holeCount _ (by omega : 4*a+1≤4*a+min b j) (by omega) (by omega : 4*a+1≤4*a+i)
      (by intro z l u;rw [q _ (by omega)];omega)]
    split <;> omega
  · intro z l p;rw [q _ (by omega)] at p;omega
  change pop R (4*a+k+1) (5*a)%2=1
  rw [Gap.add _ (j:=4*a+k+max b j+1) (by omega) (by omega),pop0 (by
      intro z l u;rw [q _ (by omega)];omega),Gap.add _ (j:=5*a-2) (by omega) (by omega),
      popfull (by intro z l u;rw [q _ (by omega)];omega),
      pop0 (by intro z l u;rw [q _ (by omega)];omega)]
  omega

#print axioms high
#print axioms wide
end Flex
end
end Screen.DuoPass
