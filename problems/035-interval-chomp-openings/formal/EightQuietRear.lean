import EightQuietRearBefore
import EightQuietRearFirst
import EightQuietRearLater
namespace Interval.Eight
open Quiet
variable {a : Nat}

theorem Head.beforePass (lo:31≤a) (o:a%2=1) {P:Board}
    (full:∀ x,x<a+14→P x) (_front:Front a 8 allPts 0 P)
    (frozen:∀ i,7≤i→i<14→P (2*a+i)) (y:Nat) (l:6≤y) (h:y<14) :
    Loss a 8 (Head.trigger a) (cut a 8 P y) ↔ rear a P y :=
  Rear.before lo o (headLaw lo) Rear.First.all full frozen l h

theorem Next.beforePass (lo:31≤a) (o:a%2=1) {P:Board}
    (full:∀ x,x<a+14→P x) (_front:Front a 8 allPts 0 P)
    (frozen:∀ i,7≤i→i<14→P (2*a+i)) (y:Nat) (l:6≤y) (h:y<14) :
    Loss a 8 (Next.gTrig a) (cut a 8 P y) ↔ rear a P y :=
  Rear.before lo o (nextLaw lo) Rear.Later.all full frozen l h

#print axioms Head.beforePass
#print axioms Next.beforePass
end Interval.Eight

