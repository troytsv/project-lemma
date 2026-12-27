import DuoPassNestFail
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

structure Wave (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (4*a) P
  a0 : ¬P (4*a)
  il : 4≤i
  iu : i+2≤m
  ie : i%2=0
  head : ∀ z,4*a<z → z<4*a+i → P z
  miss : ¬P (4*a+i)
  fill : (∀ z,4*a+k<z → z≤4*a+k+i+1 → P z) ∨
    (¬P (4*a+k+3) ∧ pop P (4*a+k+3) (5*a)%2=0)
  cap : ∀ z,P z→z<5*a
  parity : pop P (4*a+1) (5*a)%2=1

def Rule (a c k m : Nat) := ∀ {P:Board} {i j b:Nat}, Wave a c k m i P →
  4≤j → j%2=0 → (j<i ∧ b=j ∨ j=i ∧ j+1<b ∧ b≤k+j+1) →
  ys a k (duo a c P (3*a+(j+1)) (3*a+b)) %2=0 →
  Answer a c P (3*a+(j+1)) (3*a+b)
end Nest
end
end Screen.DuoPass.Film
