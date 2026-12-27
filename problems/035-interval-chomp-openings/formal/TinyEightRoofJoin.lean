import TinyEightRoof
import EightQuietV
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}
theorem basic (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) : Basic a g :=
  ⟨fun f u c=>Little.loss lo o hg f u c,fun f u c _ h=>Little.attack lo o hg f u c h⟩

theorem lowPass (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (front:Front a 8 allPts 0 P) (full:∀ x,x<2*a-g→P x) (alive:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i))
    (l:y=1 ∨ y=3 ∨ y=5) :
    goodAt a 8 (Regular.mark a g) P (a+y) ↔ fire a g y P :=
  short lo o hg (basic lo o hg) front full alive l

#print axioms lowPass
end
end Interval.Eight.Roof
