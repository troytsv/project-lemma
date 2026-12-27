import CoastPassHRillLaw
import TiltNest
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {g h:Nat}
theorem nested (s:Bounds a c k m) : NestLaw a c k m := by
  intro g h P f l u w e o q cap ev
  exact FifthHigh.nest s f l u w e o q cap ev

theorem port (s:Bounds a c k m) (f:Room a c (3*a) P)
    (l:3≤g) (u:g+2≤h) (w:h≤m-2) (e:g%2=1) (o:h%2=0)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m))
    (cap:∀ z,P z→4*a<z→4*a+k+g<z ∧ z<4*a+k+h)
    (ev:ys a k P%2=0) : Loss a c off P :=
  Rill.loss s (.inr ⟨e,o⟩) (fun _=>nested s) ⟨f,by omega,u,w,q,cap,ev⟩

#print axioms port
end
end Screen.DuoPass.Film.High
