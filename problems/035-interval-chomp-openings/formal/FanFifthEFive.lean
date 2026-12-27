import FanFifthETriSmall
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

theorem largeShear (s:Bounds a c k m) (b:i=m-1 ∨ i=m-2) (l:5≤j) (u:j<m)
    (f:Room a c (4*a-1) P)
    (top:∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+j)) :
    ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  have p : P (3*a+4) := f.haveAt _ (by omega) (by omega)
  let T:=cut a c P (3*a+4)
  intro w
  refine (Interval.recursion.mp w).2 ⟨_,p,FifthHigh.Shear.Gaps.win (P:=T) (j:=4) s
    ⟨by omega,by omega,⟨f.toReady.keep s.toSize (by omega),fun z l u=>
      ⟨f.haveAt z l (by omega),by unfold D;omega⟩⟩,?_,?_,?_,?_⟩⟩
  · intro z v;unfold T cut D
    by_cases l:3*a+z<4*a-1
    · rw [and_iff_right (f.haveAt _ (by omega) l)];omega
    rw [top _ (by omega)];omega
  · intro z e l;have :=(top _ (by omega)).mp e.1
    have :=e.2;unfold D at this;omega
  · have a₁:=popDrop (P:=fun _=>True) (Q:=T) (by omega:4*a+1≤4*a+2)
      (by omega:4*a+2<4*a+4) trivial (by
        intro z l u;unfold T cut D;rw [top _ (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at a₁;omega
  have a₂:=popDrop (P:=fun _=>True) (Q:=T) (by omega:4*a+k+4+1≤4*a+k+j)
    (by omega:4*a+k+j<5*a-1) trivial (by
      intro z l u;unfold T cut D;rw [top _ (by omega),true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at a₂;omega

#print axioms largeShear
end
end Screen.DuoPass.FanFifth
