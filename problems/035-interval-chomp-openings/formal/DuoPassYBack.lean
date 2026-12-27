import DuoPassYBand
import DuoPassYComplete
import CrestPassFifth
import FanFifthJoin
import EdgeFifth
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open Layers

def P2 (a c m : Nat) := ∀ i, 3≤i → i<m → i%2=1 → Loss a c off (puncture a c 2 i)

theorem back (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (p : P2 a c m)
    (l : 3≤i) (b : i<m) (o : i%2=1) :
    Loss a c off (clip (5*a) (duo a c (bare a c) (3*a+i) (5*a+1))) := by
  have :=s.length;have :=s.cm
  have e : clip (5*a) (duo a c (bare a c) (3*a+i) (5*a+1))=puncture a c 2 i := by
    funext z;apply propext;unfold clip duo bare board nil puncture cut ground D
    by_cases t : Physical.Board a c z <;> simp [t] <;> omega
  rw [e];exact p i l b o

theorem strandBack (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (p : P2 a c m)
    (e : joints m u v) (l : v≤i) (b : i≤u) (o : i%2=1) :
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) (3*a+i) (5*a+1))) := by
  have :=s.length;have :=s.cm;have :=s.em;unfold joints at e
  have e' : clip (5*a) (duo a c (upon a c (strand a m u v)) (3*a+i) (5*a+1))=puncture a c 2 i := by
    funext z;apply propext;unfold clip duo upon strand puncture cut ground D
    by_cases t : Physical.Board a c z <;> simp [t] <;> omega
  rw [e'];exact p i (by omega) (by omega) o

def FinalPoint (a c : Nat) :=
  Loss a c off (clip (5*a) (duo a c (bare a c) (4*a-1) (3*a+1)))


#print axioms back
#print axioms strandBack

end
end Screen.DuoPass.Y

