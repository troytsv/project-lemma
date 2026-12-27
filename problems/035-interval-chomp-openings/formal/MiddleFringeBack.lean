import MiddleFringeBackBay

namespace Screen.Coast
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo

open FifthHigh
theorem backShear (s : Bounds a c k m) (b : i=m-1 ∨ i=m-2)
    (f : Room a c (4*a-1) P)
    (top : ∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+3)) :
    Answer a c P (4*a-2) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (4*a-2) (3*a+2)
  have room : Room a c (3*a) P := ⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  have hi (z) (l:4*a-1≤z) :
      R z ↔ z=4*a ∨ z=4*a+1 ∨ 4*a+k+4≤z ∧ z<4*a+k+(m-1) := by
    unfold R Interval.duo cut D;rw [top z l];omega
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠2 ∧ z≠k+(m-1) ∧ z≠k+m := by
    by_cases e:3*a+z<4*a-1
    · unfold R Interval.duo cut D;rw [and_iff_right (f.haveAt _ (by omega) e)];omega
    rw [hi _ (by omega)];omega
  refine ⟨f.haveAt _ (by omega) (by omega),⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    Back.Bay.loss s (i:=2) (j:=k+(m-1)) (P:=R)
      ⟨CrestPass.kept s.toSize room (by omega) (by omega),⟨rfl,rfl⟩,q,
      (hi _ (by omega)).mpr (by omega),fun z p l=>by have :=(hi _ (by omega)).mp p;omega,?_⟩⟩
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
    Rim.popAdd _ (j:=4*a+k+(m-1)) (by omega : 4*a+k+4≤4*a+k+(m-1)) (by omega),
    pop0 (l:=4*a+k+1) (by intro z b e t;have :=(hi _ (by omega)).mp t;omega),
    popfull (by intro z b e;rw [hi _ (by omega)];omega),
    pop0 (by intro z b e t;have :=(hi _ (by omega)).mp t;omega)]
  omega
#print axioms backShear
end
end Screen.Coast
