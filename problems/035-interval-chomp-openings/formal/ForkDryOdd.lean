import ForkDrySolo
import FanFifthRowsSync
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem synced (s : Bounds a c k m) : Sync a c k m :=
  fun g q1 q2 e => FanFifth.sync s g q1 q2 e

theorem solo (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2)) (x1 : P (4*a+1))
    (cap : ∀ z, P z → 4*a+1<z → 4*a+k<z ∧ z<5*a) (a0 : P (4*a)) (hm : P (3*a+(k+m)))
    (d : hs a P%2=1) (y : ys a k P%2=1) : Loss a c off P :=
  Mesh.loss s (synced s) ⟨f,q0,q1,q2,x1,cap,a0,hm,y⟩ d


#print axioms solo
end
end Screen.DuoPass.Middle
