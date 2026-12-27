import EightHeadFrostFront
namespace Interval.Eight
variable {a:Nat}

theorem Head.frontPass (lo:31≤a) (o:a%2=1) {P:Board} (full:∀ x,x<a+14→P x)
    (_front:Front a 8 allPts 0 P) (y:Nat) (h:y<6) :
    Loss a 8 (Head.trigger a) (cut a 8 P y) ↔ Head.before a P y := by
  exact Frost.fore lo full o (.inl rfl:3=3∨3=4) h

theorem Next.frontPass (lo:31≤a) (o:a%2=1) {P:Board} (full:∀ x,x<a+14→P x)
    (_front:Front a 8 allPts 0 P) (y:Nat) (h:y<6) :
    Loss a 8 (Next.gTrig a) (cut a 8 P y) ↔ Next.before a P y := by
  exact Frost.fore lo full o (.inr rfl:4=3∨4=4) h
#print axioms Head.frontPass
#print axioms Next.frontPass
end Interval.Eight
