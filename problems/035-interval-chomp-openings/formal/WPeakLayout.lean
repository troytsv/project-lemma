import WPeakRange
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem afterStrip (b : n≤i) (q : i+r=g) :
    Layout a p n g (5*p+8+n+i) (strip a p i r) := by
  induction r generalizing i with
  | zero => rw [strip,show i=g by omega];exact .stop
  | succ r ih =>
    rw [strip]
    exact .add (.V b (by omega)) (ih (i:=i+1) (by omega) (by omega))

theorem afterPairs (b : p+3≤i) (q : i+r=n) (t : n≤g) :
    Layout a p n g (5*p+8+2*i) (pairs a p i r ++ strip a p n (g-n)) := by
  induction r generalizing i with
  | zero =>
    rw [pairs,List.nil_append,show 5*p+8+2*i=5*p+8+n+n by omega]
    exact afterStrip (by omega) (by omega)
  | succ r ih =>
    have v : i<n := by omega
    rw [pairs,List.append_assoc]
    refine .add (.L b v) ?_
    rw [show 5*p+8+2*i+1=5*p+9+2*i by omega]
    refine .add (.M b v) ?_
    rw [show 5*p+9+2*i+1=5*p+8+2*(i+1) by omega]
    exact ih (i:=i+1) (by omega) (by omega)

theorem afterBand (s : Size a p n g) (q : i+r+1=p) :
    Layout a p n g (18+7*i) (band a p i r ++ (endcap a p ++
        (pairs a p (p+3) (n-(p+3)) ++ strip a p n (g-n)))) := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  induction r generalizing i with
  | zero =>
    rw [band,List.nil_append,show i=p-1 by omega]
    refine .add (.X (by omega)) ?_
    rw [show 18+7*(p-1)+1=19+7*(p-1) by omega]
    refine .add (.F (by omega)) ?_
    rw [show 19+7*(p-1)+1=7*p+13 by omega]
    refine .add .Z ?_
    rw [show 7*p+13+1=5*p+8+2*(p+3) by omega]
    exact afterPairs (by omega) (by omega) (by omega)
  | succ r ih =>
    have h : i+1<p := by omega
    rw [band,List.append_assoc]
    refine .add (.X (by omega)) ?_
    rw [show 18+7*i+1=19+7*i by omega]
    refine .add (.F (by omega)) ?_
    rw [show 19+7*i+1=20+7*i by omega]
    refine .add (.W h) ?_
    rw [show 20+7*i+1=21+7*i by omega]
    refine .add (.E h) ?_
    rw [show 21+7*i+1=22+7*i by omega]
    refine .add (.T h) ?_
    rw [show 22+7*i+1=23+7*i by omega]
    refine .add (.R h) ?_
    rw [show 23+7*i+1=24+7*i by omega]
    refine .add (.U h) ?_
    rw [show 24+7*i+1=18+7*(i+1) by omega]
    exact ih (i:=i+1) (by omega)

theorem layout (s : Size a p n g) : Layout a p n g 0 (word a p n g) := by
  have := s.start
  exact .add (.T0 (i:=0) (by decide)) <| .add (.R0 (i:=0) (by decide)) <| .add (.U0 (i:=0) (by decide)) <|
    .add .A <| .add (.E0 (i:=0) (by decide)) <| .add (.T0 (i:=1) (by decide)) <| .add (.R0 (i:=1) (by decide)) <| .add (.U0 (i:=1) (by decide)) <|
    .add .B <| .add (.E0 (i:=1) (by decide)) <| .add (.T0 (i:=2) (by decide)) <| .add (.R0 (i:=2) (by decide)) <| .add (.U0 (i:=2) (by decide)) <|
    .add .C <| .add (.E0 (i:=2) (by decide)) <| .add (.T0 (i:=3) (by decide)) <| .add (.R0 (i:=3) (by decide)) <| .add (.U0 (i:=3) (by decide)) <|
    afterBand (i:=0) s (by omega)
#print axioms layout
end
end Current.Wide.Peak

