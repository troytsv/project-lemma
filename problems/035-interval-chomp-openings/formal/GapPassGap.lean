import GapPassStitchPlay
import DuoPassJGateBasic
import DuoPassGap
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

open DuoPass DuoPass.Y.Jump DuoPass.FifthHigh
/-- Extended version of Y.Jump.gate for the even attacks above 2. -/
theorem before (s : Bounds a c k m) (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1)
    (lb:4≤b) (hb:b≤i) (eb:b%2=0) (l : j+2≤x) (v : x<m) (e : x%2=1) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (3*a+k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  have f :=punctureRoom s il ij u
  let R:=duo a c (puncture a c i j) (3*a+b) (3*a+k+x)
  have q (z) (l : 2*a≤z) : R z ↔ z≠3*a+b ∧ z≠3*a+j ∧ z≠3*a+k+x ∧
      (z<4*a+b ∨ (4*a+k+j<z ∧ z<4*a+k+x)) := by
    unfold R;rw [duo_eq,punctureEq s il ij u l];unfold Gone D;omega
  change Loss a c off R
  apply GapPass.tower (b:=b) s (fun {_}=>FifthHigh.paired s)
  refine ⟨CrestPass.kept s.toSize f (by omega) (by omega),by omega,?_,?_,by intro;constructor <;> rw [q _ (by omega)] <;> omega,?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  · intro z l p;rw [q _ (by omega)] at p;omega
  · have p : puncture a c i j (3*a+b) := by rw [punctureEq s il ij u (by omega)];omega
    have t : cut a c (puncture a c i j) (3*a+b) (3*a+k+x) := by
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


theorem last (s : Bounds a c k m) (il:4≤i) (ij:i<j) (u:j+1=m)
    (lb:4≤b) (hb:b≤i) (eb:b%2=0) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  have f :=punctureRoom s il ij (by omega : j<m)
  let R:=duo a c (puncture a c i j) (3*a+b) (4*a)
  have q (z) (l:2*a≤z) : R z ↔ z≠3*a+b ∧ z≠3*a+j ∧ z≠4*a ∧
      (z<4*a+b ∨ z=4*a+k+m) := by
    unfold R;rw [duo_eq,punctureEq s il ij (by omega) l];unfold Gone D;omega
  change Loss a c off R
  refine Edge.loss s (v:=b) (b:=b) ⟨CrestPass.kept s.toSize f (by omega) (by omega),
    by omega,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · intro z l u d;rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u d;rw [q _ (by omega),q _ (by omega)];omega
  · intro z l;rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z l v;rw [q _ (by omega)];omega
  · intro z l;rw [q _ (by omega)];omega
  have p : puncture a c i j (3*a+b) := by rw [punctureEq s il ij (by omega) (by omega)];omega
  have t : cut a c (puncture a c i j) (3*a+b) (4*a) := by
    unfold cut;rw [punctureEq s il ij (by omega) (by omega)];unfold D;omega
  unfold R duo
  rw [←Narrow.toggle (by omega) (by omega) t c,←Narrow.toggle (by omega) (by omega) p c,
    punctureDebt s il ij (by omega)]

theorem gapEven (s : Bounds a c k m) (il:4≤i) (_ei:i%2=0) (ij:i<j) (u:j<m) (o:j%2=1)
    (b:Nat) (lb:4≤b) (hb:b≤i) (eb:b%2=0) :
    Loss a c off (duo a c (puncture a c i j) (3*a+b) (gapMove a m i j (3*a+b))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.e;have :=s.w
  by_cases h : j=m-1
  · rw [show gapMove a m i j (3*a+b)=4*a by unfold gapMove;repeat' split <;> try omega]
    exact last s il ij (by omega) lb hb eb
  rw [show gapMove a m i j (3*a+b)=3*a+k+(m-1) by unfold gapMove;repeat' split <;> try omega]
  exact before s il ij u o lb hb eb (by omega) (by omega) (by omega)
#print axioms gapEven
end Pivot
end
end Screen.Coast.GapPass
