import CCoveLeft
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem morePairs : Path key P16 B16 35 (pairs a p i (2*k)) P21 B21 35 := by
  induction k generalizing i with
  | zero => exact stopR
  | succ k ih =>
    rw [Nat.mul_succ,pairs2]
    exact loopR.along (ih (i:=i+2))

theorem moreStrip : Path key P26 B26 36 (strip a p i (2*k)) P29 B29 36 := by
  induction k generalizing i with
  | zero => exact stopU
  | succ k ih =>
    rw [Nat.mul_succ,strip2]
    exact loopU.along (ih (i:=i+2))

theorem leftPath (s : Size a p n g) (en : n%2=0) (ep : p%2=0) :
    Path key P0 B0 3 (fixed a p ++ (pairs a p 2 (n-2) ++ strip a p n (g-n))) P29 B29 36 := by
  have := s.start;have := s.left;have := s.upper;have := s.wide
  have hn : n-2=2*(n/2-4)+6 := by omega
  have hg : g-n=2*(p/2-2)+5 := by omega
  rw [hn,hg,pairs6,strip5]
  simpa only [List.append_assoc] using
    (((entry0 (a:=a) (p:=p)).along (morePairs (a:=a) (p:=p) (i:=8) (k:=n/2-4))).along
    ((entryU (a:=a) (p:=p) (n:=n)).along (moreStrip (a:=a) (p:=p) (i:=n+5) (k:=p/2-2))))
#print axioms leftPath
end
end Current.Cove
