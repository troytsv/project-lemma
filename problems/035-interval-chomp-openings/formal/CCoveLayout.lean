import CCoveRange
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem afterBand (q : i+r=p) :
    Layout a p n g t j (n+g+6+4*i) (band a p t j i r ++ extra a t) := by
  induction r generalizing i with
  | zero =>
    rw [show i=p by omega,band,List.nil_append]
    refine .add .I ?_
    rw [show n+g+6+4*p+1=n+g+7+4*p by omega]
    refine .add .J ?_
    rw [show n+g+7+4*p+1=n+g+8+4*p by omega]
    exact .stop
  | succ r ih =>
    have h : i<p := by omega
    rw [band,List.append_assoc]
    refine .add (.X h) ?_
    rw [show n+g+6+4*i+1=n+g+7+4*i by omega]
    refine .add (.W h) ?_
    rw [show n+g+7+4*i+1=n+g+8+4*i by omega]
    refine .add (.F h) ?_
    rw [show n+g+8+4*i+1=n+g+9+4*i by omega]
    refine .add (.T h) ?_
    rw [show n+g+9+4*i+1=n+g+6+4*(i+1) by omega]
    exact ih (i:=i+1) (by omega)

theorem beforeFence :
    Layout a p n g t j (n+g)
    (fence a p t++(band a p t j 0 p++extra a t)) := by
  exact .add .A <| .add .D <| .add .B <| .add .G <| .add .C <|
    .add .M (afterBand (i:=0) (by omega))

theorem beforeStrip (b : n≤i) (q : i+r=g) (d : Layout a p n g t j (n+g) l) :
    Layout a p n g t j (n+i) (strip a p i r ++ l) := by
  induction r generalizing i with
  | zero => rw [strip,List.nil_append,show i=g by omega];exact d
  | succ r ih =>
    rw [strip]
    exact .add (.V b (by omega)) (ih (i:=i+1) (by omega) (by omega))

theorem beforePairs (b : 2≤i) (q : i+r=n) (d : Layout a p n g t j (n+n) l) :
    Layout a p n g t j (2*i) (pairs a p i r ++ l) := by
  induction r generalizing i with
  | zero => rw [pairs,List.nil_append,show 2*i=n+n by omega]; exact d
  | succ r ih =>
    have v : i<n := by omega
    rw [pairs,List.append_assoc]
    refine .add (.R b v) (.add (.U b v) ?_)
    rw [show 2*i+1+1=2*(i+1) by omega]
    exact ih (i:=i+1) (by omega) (by omega)

theorem layout (s : Size a p n g) : Layout a p n g t j 0 (word a p n g t j) := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  exact .add .Y <| .add .H <| .add .Z <| .add .K <|
    beforePairs (i:=2) (by decide) (by omega) <|
    beforeStrip (i:=n) (by omega) (by omega) beforeFence
#print axioms layout
end
end Current.Cove
