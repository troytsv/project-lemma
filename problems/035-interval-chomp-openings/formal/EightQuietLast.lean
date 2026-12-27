import EightQuietLastLaw
import TinyEightLow
namespace Interval.Eight
variable {a : Nat} {P : Board}

theorem Head.lastPass (lo:31≤a) (o:a%2=1)
    (f:Front a 8 allPts 0 P) (u:∀ x,x<2*a-3→P x) (v:∀ i,7≤i→i<a-3→P (2*a+i)) :
    ¬goodAt a 8 (Head.trigger a) P (a-1) :=
  Last.first lo o (fun h c l p z v w n=>Rock.loss lo o (.inl rfl) h c l p z v w n) f u v

theorem Next.lastPass (lo:31≤a) (o:a%2=1)
    (f:Front a 8 allPts 0 P) (u:∀ x,x<2*a-4→P x) (v:∀ i,7≤i→i<a-5→P (2*a+i)) :
    goodAt a 8 (Next.gTrig a) P (a-1) ↔ lastGate a P :=
  Last.later lo o (fun h c l p z v w n=>Rock.loss lo o (.inr rfl) h c l p z v w n) f u v

#print axioms Head.lastPass
#print axioms Next.lastPass
end Interval.Eight
