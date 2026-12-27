import WPeakLengths
import WPeakEnd
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem pairsPath (a p i k : Nat) :
    Path key P125 B125 20 (pairs a p i (2*k)) P130 B130 20 := by
  induction k generalizing i with
  | zero => exact pairOff
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,pairsBoth]
    exact pairLap.along (ih _)

theorem stripPath (a p i k : Nat) :
    Path key P138 B138 7 (strip a p i (2*k)) P141 B141 7 := by
  induction k generalizing i with
  | zero => exact stripOff
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,stripBoth]
    exact stripLap.along (ih _)

theorem tail (s : Size a p n g) (en : n%2=0) (ep : p%2=0) :
    Path key P114 B114 57 (endcap a p ++
      (pairs a p (p+3) (n-(p+3)) ++ strip a p n (g-n))) P144 B144 1 := by
  have := s.start;have := s.left;have := s.upper;have := s.wide
  let k := (n-(p+10))/2
  let v := (g-n-5)/2
  have hk : n-(p+3)=4+(2*k+3) := by unfold k;omega
  have hv : g-n=2+(2*v+3) := by unfold v;omega
  have a0:=closeBand (a:=a) (p:=p)
  have a1:=pairsPath a p (p+3+4) k
  have a2:=cross (a:=a) (p:=p) (i:=p+3+4+2*k) (n:=n)
  have a3:=stripPath a p (n+2) v
  have a4:=lastStrip (a:=a) (p:=p) (i:=n+2+2*v)
  rw [hk,hv,pairsBoth,pairsBoth a p _ (2*k),stripBoth,stripBoth a p _ (2*v)]
  simpa only [List.append_assoc] using a0.along (a1.along (a2.along (a3.along a4)))
#print axioms tail
end
end Current.Wide.Peak

