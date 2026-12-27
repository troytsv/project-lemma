import CoastPassFlexHigh
import CoastPassIslandFinal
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

theorem low (lb : 3≤b) (ub : b<n+i)
    (w : (b≤i ∧ b%2=1) ∨ (i<b ∧ b%2=0) ∨ n≤b) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (4*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f :=punctureRoom s il ij u
  let R:=duo a c (puncture a c i j) (3*a+b) (4*a+1)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+b ∧ z≠3*a+j ∧ z≠4*a+1 ∧ z≠4*a+i ∧
      (z<4*a+min b j ∨ (4*a+k+max b j<z ∧ z<5*a)) := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  have p : puncture a c i j (3*a+b) := by rw [punctureEq s il ij u (by omega)];omega
  have debt : pop (CrestPass.hole a R) 1 (a+1)%2=0 :=
    oddPlus (by omega) (by omega) p (by omega) (by rw [punctureDebt s il ij u]) c
  have x : pop R (4*a+2) (4*a+n+1) = min b j-2-(if 4*a+i<4*a+min b j then 1 else 0):=by
    rw [holeCount _ (by omega : 4*a+2≤4*a+min b j) (by omega) (by omega : 4*a+2≤4*a+i)
      (by intro z l u;rw [q _ (by omega)];omega)]
    omega
  have f' : Room a c (3*a) R := CrestPass.kept s.toSize f (by omega) (by omega)
  have q0 : R (3*a) := by rw [q _ (by omega)];omega
  have q1 : R (3*a+1) := by rw [q _ (by omega)];omega
  change Loss a c off R
  by_cases g : n<b
  · refine xEven s f' q0 q1 ?_ (by split at x <;> omega) debt ?_
    · intro z p;by_cases e : z≤4*a
      · exact .inl e
      rw [q _ (by omega)] at p;omega
    apply maxTwo (i:=b) (j:=b)
    intro z l u p;unfold CrestPass.hole at p;rw [q _ (by omega)] at p;omega
  have y : pop R (4*a+k+1) (5*a) = n-max b j := by
    rw [Gap.add _ (j:=4*a+k+max b j+1) (by omega) (by omega),pop0 (by
      intro z l u;rw [q _ (by omega)];omega),popfull (by intro z l u;rw [q _ (by omega)];omega)]
    omega
  have sync : R (4*a) ↔ R (3*a+k+n) := by rw [q _ (by omega),q _ (by omega)];omega
  have cap : ∀ z, R z → Narrow.segment a k n z := by
    intro z p;by_cases e : z≤4*a
    · exact .inl e
    rw [q _ (by omega)] at p;unfold Narrow.segment;omega
  have miss : ∃ i, 2≤i ∧ i≤n ∧ ¬R (3*a+i) := ⟨j,by omega,by omega,by rw [q _ (by omega)];omega⟩
  by_cases d : j<b
  · refine Narrow.bothEven s f' q0 q1 sync cap (by split at x <;> omega)
      (by omega) debt ?_ miss
    intro r l u;rw [q _ (by omega)];omega
  exact bothOddBound s f' q0 q1 cap miss
    ⟨2,by omega,by omega,by omega,by rw [q _ (by omega)];omega,by intros;omega⟩
    (by split at x <;> omega) (by omega) debt (.inl sync)

#print axioms low
end Flex
end
end Screen.DuoPass
