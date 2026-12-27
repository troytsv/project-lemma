import WBayLabel
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem back (i r : Nat) (h : i+r=p) :
    Layout a p n g u (n+2*(g-3)+9+3*i) (band a p u i r) := by
  induction r generalizing i with
  | zero => rw [band,show i=p by omega];exact .stop
  | succ r ih =>
    rw [band]
    refine .add (.W (by omega)) <| .add (.E (by omega)) <| .add (.F (by omega)) ?_
    rw [show n+2*(g-3)+9+3*i+2+1=n+2*(g-3)+9+3*(i+1) by omega]
    exact ih (i+1) (by omega)

theorem curve : Layout a p n g u (n+2*(g-3)) (bend a p g ++ band a p u 0 p) := by
  refine .add .L <| .add .Y <| .add .J <| .add .H <| .add .D <| .add .I <| .add .G <| .add .N <| .add .K ?_
  exact back 0 p (by omega)

theorem tail (i r : Nat) (v : n≤i) (b : i+r=g-3) :
    Layout a p n g u (n+2*i) (shortRun a p i r ++ (bend a p g ++ band a p u 0 p)) := by
  induction r generalizing i with
  | zero =>
    rw [shortRun,show i=g-3 by omega]
    exact curve
  | succ r ih =>
    rw [shortRun,List.append_assoc]
    refine .add (.V v (by omega)) <| .add (.Q v (by omega)) ?_
    rw [show n+2*i+1+1=n+2*(i+1) by omega]
    exact ih (i+1) (by omega) (by omega)

theorem front (i r : Nat) (v : 3≤i) (b : i+r=n) (h : n≤g-3) :
    Layout a p n g u (3*i) (longRun a p i r ++ (shortRun a p n (g-3-n) ++
      (bend a p g ++ band a p u 0 p))) := by
  induction r generalizing i with
  | zero =>
    rw [longRun,show i=n by omega,show 3*n=n+2*n by omega]
    exact tail n (g-3-n) (by omega) (by omega)
  | succ r ih =>
    rw [longRun,List.append_assoc]
    refine .add (.R v (by omega)) <| .add (.U (by omega)) <| .add (.T (by omega)) ?_
    rw [show 3*i+2+1=3*(i+1) by omega]
    exact ih (i+1) (by omega) (by omega)

theorem layout (s : Size a p n g) : Layout a p n g u 0 (tape a p n g u) := by
  have := s.left;have := s.wide;have := s.low;have := s.right
  exact .add .A <| .add (.U (i:=0) (by omega)) <| .add (.T (i:=0) (by omega)) <|
        .add .B <| .add (.U (i:=1) (by omega)) <| .add (.T (i:=1) (by omega)) <|
        .add .C <| .add (.U (i:=2) (by omega)) <| .add (.T (i:=2) (by omega)) <|
        front 3 (n-3) (by decide) (by omega) (by omega)
#print axioms layout
end
end Current.Wide.Bay

