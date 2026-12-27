import DuoPassJCenter
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}


theorem high (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1)
    (l : m<x) (b : x<a) (e : x≤k+j+1 ∨ (x-k)%2=0) :
    Loss a c off (duo a c (puncture a c i j) (3*a+x) (4*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  let P:=puncture a c i j
  have f :=punctureRoom s il ij u
  let R:=duo a c P (3*a+x) (4*a+1)
  have q (z) (h : 2*a≤z) :
      R z ↔ z≠3*a+x ∧ z≠3*a+j ∧
      (z≤4*a ∨ (4*a+2≤z ∧ z<4*a+j ∧ z≠4*a+i) ∨ (4*a+k+j<z ∧ z<4*a+x)) := by
    unfold R P;rw [duo_eq,punctureEq s il ij u h];unfold Gone D;omega
  have d : pop (CrestPass.hole a R) 1 (a+1)%2=0 := by
    apply Eq.trans (congrArg (·%2) (show pop (CrestPass.hole a R) 1 (a+1)=2 from ?_)) rfl
    rw [Gap.add _ (j:=2) (by omega) (by omega),pop0 (by
      intro z l u h;unfold CrestPass.hole at h;rw [q _ (by omega)] at h;omega),Nat.zero_add]
    apply CrestPass.countTwo (i:=j) (x:=x) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega
  have q0 : R (3*a) := by rw [q _ (by omega)];omega
  have q1 : R (3*a+1) := by rw [q _ (by omega)];omega
  have ff : Room a c (3*a) R := kept s.toSize f (by omega) (by omega)
  have ev : pop R (4*a+2) (4*a+m+1)%2=0 := by
    rw [Narrow.holeCount R (by omega : 4*a+2≤4*a+j) (by omega) (by omega : 4*a+2≤4*a+i)
        (by intro z l u;rw [q _ (by omega)];omega),ite_eq_left (by omega)];omega
  change Loss a c off R
  by_cases v : x≤k+j+1
  · refine Narrow.xEven s ff q0 q1 ?_ ev d (maxTwo (i:=x) (j:=x) ?_)
    · intro z p;by_cases h : 2*a≤z
      · rw [q _ h] at p;omega
      omega
    intro z l b p;unfold CrestPass.hole at p;rw [q _ (by omega)] at p;omega
  refine Narrow.bothFree s (FifthHigh.pureY s) ff q0 q1 ?_ ev ?_ d ?_ ⟨j,by omega,by omega,?_⟩
  · intro z p;by_cases h : 2*a≤z
    · rw [q _ h] at p;omega
    omega
  · rw [Gap.add R (j:=4*a+k+j+1) (by omega) (by omega),pop0 (by intro z l u;rw [q _ (by omega)];omega),
        Gap.add R (j:=4*a+x) (by omega) (by omega),
        popfull (by intro z l u;rw [q _ (by omega)];omega),
        pop0 (by intro z l u;rw [q _ (by omega)];omega)]
    omega
  · intro z l b;rw [q _ (by omega)];omega
  rw [q _ (by omega)];omega
#print axioms high

end
end Screen.DuoPass.Y.Jump

