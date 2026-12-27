import DuoPassWetCore
import TiltNest
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open FifthHigh Narrow

variable {h:Nat}

theorem wetEarly (s:Bounds a c k m) (f:Room a c (3*a) P)
    (l:4≤i) (u:i+4≤h) (w:h≤m-2) (e:i%2=0) (o:h%2=0)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠i+1 ∧ z≠k+h ∧ z≠k+m))
    (cap:∀ z,P z→4*a<z→z<4*a+i ∨ 4*a+k+(i+1)<z ∧ z<4*a+k+h)
    (head:P (4*a+1)) (ev:ys a k P%2=1) (b:3≤t) (d:t≤i) :
    ¬goodAt a c off P (3*a+t) :=
  (wetReply s (fun {_} {_} {_}=>FifthHigh.nestTwo s) f l u w e o q cap head ev b d).reject

#print axioms wetEarly
end
end Screen.DuoPass.Film
