import WPeakJoin
import WPeakRead
import WPeakLayout
import WPeakMap
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem peak (s : Size a p n g) (en : n%2=0) (ep : p%2=0) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) (target a p) := by
  have m := layout s
  refine Wide.verify (n:=4*a) (certificate s en ep) start initial keySkip
    (m.order s) (m.full s) ?_ (checkRead s) ?_ (below s)
  · have := s.left;have := s.wide
    unfold canvas;omega
  intro d u
  obtain ⟨_,f,_⟩ := m.entry u
  exact f.matching s

theorem last (s : EvenCut.Size a p) :
    Loss a p (EvenCut.earlier a p) (cut a p (EvenCut.freeGame a p) (a+p-5)) := by
  have := s.offset;have := s.wide;have := s.aEven;have := s.cEven
  let k := p-4
  let n := a-3*k-4
  have e : Size a k n (n+k+1) := by
    unfold n k;constructor <;> omega
  have r := peak e (by unfold n k;omega) (by unfold k;omega)
  unfold target at r
  rw [show k+4=p by unfold k;omega,show a+k-1=a+p-5 by unfold k;omega] at r
  exact r
#print axioms peak
#print axioms last
end
end Current.Wide.Peak

