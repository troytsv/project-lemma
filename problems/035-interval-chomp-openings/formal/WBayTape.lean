import WBayZone
import WBayRange
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

/-- All L, U and Y in increasing subscript, excluding the fixed U reply.
    Then read the negative indices and the W,E,F triples. -/
def start3 (a p : Nat) : List Ink :=
  [⟨tagA,p+0,true⟩,⟨tagU,a+p+0,true⟩,⟨tagT,2*a+p+0,true⟩,
   ⟨tagB,p+1,true⟩,⟨tagU,a+p+1,true⟩,⟨tagT,2*a+p+1,true⟩,
   ⟨tagC,p+2,true⟩,⟨tagU,a+p+2,true⟩,⟨tagT,2*a+p+2,true⟩]
def trip (a p i : Nat) : List Ink :=
  [⟨tagR,p+i,true⟩,⟨tagU,a+p+i,true⟩,⟨tagT,2*a+p+i,true⟩]
def longRun (a p i : Nat) : Nat → List Ink
  | 0 => []
  | n+1 => trip a p i ++ longRun a p (i+1) n
def couple (a p i : Nat) : List Ink :=
  [⟨tagU,a+p+i,true⟩,⟨tagT,2*a+p+i,true⟩]
def shortRun (a p i : Nat) : Nat → List Ink
  | 0 => []
  | n+1 => couple a p i ++ shortRun a p (i+1) n
def bend (a p g : Nat) : List Ink :=
  [⟨tagU,a+p+(g-3),true⟩,⟨tagY,2*a+p+(g-3),true⟩,⟨tagU,a+p+(g-1),true⟩,
   ⟨tagH,a-3,true⟩,⟨tagD,2*a-3,true⟩,
   ⟨tagI,a-3+1,true⟩,⟨tagG,2*a-3+1,true⟩,⟨tagJ,a-3+2,true⟩,⟨tagK,2*a-3+2,true⟩]
def col (a p u i : Nat) : List Ink :=
  [⟨tagW,a+i,true⟩,⟨tagE,2*a+i,decide (2*a+i≠u)⟩,⟨tagF,2*a-p-3+i,true⟩]
def band (a p u i : Nat) : Nat → List Ink
  | 0 => []
  | n+1 => col a p u i ++ band a p u (i+1) n
def tape (a p n g u : Nat) :=
  start3 a p ++ (longRun a p 3 (n-3) ++ (shortRun a p n (g-3-n) ++
  (bend a p g ++ band a p u 0 p)))

inductive Spot (a p n g u : Nat) : Nat → Ink → Prop
| A : Spot a p n g u 0 ⟨tagA,p,true⟩
| B : Spot a p n g u 3 ⟨tagB,p+1,true⟩
| C : Spot a p n g u 6 ⟨tagC,p+2,true⟩
| R {i : Nat} : 3≤i → i<n → Spot a p n g u (3*i) ⟨tagR,p+i,true⟩
| U {i : Nat} : i<n → Spot a p n g u (3*i+1) ⟨tagU,a+p+i,true⟩
| T {i : Nat} : i<n → Spot a p n g u (3*i+2) ⟨tagT,2*a+p+i,true⟩
| V {i : Nat} : n≤i → i<g-3 → Spot a p n g u (n+2*i) ⟨tagU,a+p+i,true⟩
| Q {i : Nat} : n≤i → i<g-3 → Spot a p n g u (n+2*i+1) ⟨tagT,2*a+p+i,true⟩
| L : Spot a p n g u (n+2*(g-3)) ⟨tagU,a+p+(g-3),true⟩
| Y : Spot a p n g u (n+2*(g-3)+1) ⟨tagY,2*a+p+(g-3),true⟩
| J : Spot a p n g u (n+2*(g-3)+2) ⟨tagU,a+p+(g-1),true⟩
| H : Spot a p n g u (n+2*(g-3)+3) ⟨tagH,a-3,true⟩
| D : Spot a p n g u (n+2*(g-3)+4) ⟨tagD,2*a-3,true⟩
| I : Spot a p n g u (n+2*(g-3)+5) ⟨tagI,a-3+1,true⟩
| G : Spot a p n g u (n+2*(g-3)+6) ⟨tagG,2*a-3+1,true⟩
| N : Spot a p n g u (n+2*(g-3)+7) ⟨tagJ,a-3+2,true⟩
| K : Spot a p n g u (n+2*(g-3)+8) ⟨tagK,2*a-3+2,true⟩
| W {i : Nat} : i<p → Spot a p n g u (n+2*(g-3)+9+3*i) ⟨tagW,a+i,true⟩
| E {i : Nat} : i<p → Spot a p n g u (n+2*(g-3)+9+3*i+1) ⟨tagE,2*a+i,decide (2*a+i≠u)⟩
| F {i : Nat} : i<p → Spot a p n g u (n+2*(g-3)+9+3*i+2) ⟨tagF,2*a-p-3+i,true⟩

inductive Layout (a p n g u : Nat) : Nat → List Ink → Prop
| stop : Layout a p n g u (n+2*(g-3)+9+3*p) []
| add {i : Nat} {d : Ink} {l : List Ink} : Spot a p n g u i d → Layout a p n g u (i+1) l →
      Layout a p n g u i (d::l)

end
end Current.Wide.Bay

