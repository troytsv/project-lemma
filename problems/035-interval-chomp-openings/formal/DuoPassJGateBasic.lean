import DuoPassJProof
import CoastPassLightFinal
import GapPassTowerPlay
import ZeroPassLift
import EdgeFifthLastQ
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem p2Bound (s : Bounds a c k m) : P2 a c m := p2 s (FifthHigh.pureY s) (light s (base s))

theorem punctureRoom (s : Bounds a c k m) (l : 4≤i) (d : i<j) (u : j<m) :
    Room a c (3*a) (puncture a c i j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have g : Room a c (3*a) (ground a c i) := by
    apply frontRoom s.region (by omega)
    refine ⟨fun _ p=>p.2.1,fun _ l p=>⟨by omega,p,by omega⟩,?_⟩
    rintro y ⟨e,_,q⟩ x p d
    unfold D at d;exact ⟨by omega,p,by omega⟩
  exact ⟨g.toReady.keep s.toSize (by omega),fun x v b=>⟨g.haveAt _ v b,by unfold D;omega⟩⟩

theorem punctureEq (s : Bounds a c k m) (l : 4≤i) (d : i<j) (u : j<m) (b : 2*a≤z) :
    puncture a c i j z ↔ z<5*a ∧ z≠4*a+i ∧ z≠3*a+j ∧ (z<4*a+j ∨ 4*a+k+j<z) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have p : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega];exact fullAfter s.region (by omega) _
  unfold puncture cut ground D;rw [and_iff_right p];omega

theorem punctureDebt (s : Bounds a c k m) (l : 4≤i) (d : i<j) (u : j<m) :
    pop (CrestPass.hole a (puncture a c i j)) 1 (a+1)=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  apply popSingle (x:=j) (by omega) (by omega)
  · unfold CrestPass.hole;rw [punctureEq s l d u (by omega)];omega
  intro z b v p;unfold CrestPass.hole at p;rw [punctureEq s l d u (by omega)] at p;omega

theorem punctureOdd (s : Bounds a c k m) (l : 4≤i) (d : i<j) (u : j<m) (o : j%2=1) :
    pop (puncture a c i j) (4*a+k+3) (5*a)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  rw [Gap.add _ (j:=4*a+k+j+1) (by omega) (by omega),pop0 (by
      intro z b v;rw [punctureEq s l d u (by omega)];omega),popfull (by
      intro z b v;rw [punctureEq s l d u (by omega)];omega)]
  omega

theorem punctureFrame (s : Bounds a c k m) (l : 4≤i) (d : i<j) (u : j<m) (o : j%2=1) :
    Frame a k m j (puncture a c i j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have q (z) := punctureEq (z:=z) s l d u
  refine ⟨by omega,u,o,?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z l u e v;rw [q _ (by omega),q _ (by omega)];omega
  · intro z l u e;rw [q _ (by omega),q _ (by omega)];omega
  intro z l u;rw [q _ (by omega)];omega

#print axioms p2Bound
#print axioms punctureFrame

end
end Screen.DuoPass.Y.Jump

