import FanFifthETriSmall
import FanFifthEFrame
import CoastPassPocket
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead

theorem triZero (s:Bounds a c k m) (b:i=m-1 ∨ i=m-2) (f:Room a c (4*a-1) P)
    (top:∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+3)) :
    Answer a c P (4*a) (4*a+k+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e; have :=s.odd
  let T:=duo a c P (4*a) (4*a+k+2)
  have q(z)(l:4*a<z)(u:z<4*a+k+2):T z ↔ z≠4*a+2 ∧ z≠4*a+i := by
    unfold T;rw [duo_eq,top _ (by omega)];unfold Gone D;omega
  have tail(j)(l:1≤j)(u:j<m) : FifthHigh.Fork.tail a k j T=
      (5*a-1)-max (4*a+k+j+1) (4*a+k+4) := by
    let B:=max (4*a+k+j+1) (4*a+k+4)
    have e(z)(l:4*a+k+j+1≤z)(u:z<5*a):T z ↔ B≤z ∧ z<5*a-1 := by
      unfold T;rw [duo_eq,top _ (by omega)];unfold B Gone D;omega
    unfold FifthHigh.Fork.tail
    have :=show 4*a+k+j+1≤B ∧ B≤5*a-1 by unfold B;omega
    rw [Rim.popAdd _ (j:=B) (by omega) (by omega),Rim.popAdd _ (j:=5*a-1) (by omega:B≤5*a-1) (by omega),
      pop0 (by intro z l u p;have :=(e _ l (by omega)).mp p;omega),
      pop0 (l:=5*a-1) (by intro z l u p;have :=(e _ (by omega) u).mp p;omega),
      popfull (by intro z l u;exact (e _ (by omega) (by omega)).mpr ⟨l,u⟩)]
    omega
  have room : Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  refine ⟨(top _ (by omega)).mpr (by omega),⟨(top _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    FifthHigh.Fork.Safe.loss (P:=T) s ⟨holdDuo s room (by omega) (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro j u;unfold T;rw [duo_eq]
    by_cases t:3*a+j<4*a-1
    · rw [and_iff_right (f.haveAt _ (by omega) t)];unfold Gone D;omega
    rw [top _ (by omega)];unfold Gone D;omega
  · intro y p v;unfold T at p;rw [duo_eq,top _ (by omega)] at p;unfold Gone D at p;omega
  · have :=Bay.twoHoles (P:=T) (by omega:4*a+1≤4*a+2) (by omega:4*a+2<4*a+i)
      (by omega:4*a+i<4*a+(k+2)) (fun z l u=>q _ l (by omega))
    unfold FifthHigh.Fork.xs;omega
  · rw [tail _ (by omega) (by omega)];omega
  intro j l u
  by_cases r:j=m
  · right;unfold FifthHigh.Fork.tail;rw [pop0 (by intros;omega)]
  rw [tail j l (by omega)]
  by_cases r:j≤3 ∨ j%2=1
  · right;omega
  left
  have d:=Ends.puncture (P:=T) (by omega:4*a+1≤4*a+2) (by omega:4*a+2<4*a+j)
      (by intro z l u;rw [q _ l (by omega)];omega)
  unfold FifthHigh.Fork.xs;omega

#print axioms triZero
end
end Screen.DuoPass.FanFifth
