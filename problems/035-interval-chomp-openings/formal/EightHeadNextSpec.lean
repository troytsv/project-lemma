import Transport
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

def Fedge (a : Nat) (P : Board) : Prop :=
  pop P (a-8) (a-2)%2=1 ∧ (P (a-6) ∨ (P (a-8) ↔ ¬P (a-7)))

def track (a:Nat) : Board := hole (a-15) (a-8)
def Closed (a:Nat) := Front a 8 (track a) 0
end
end Interval.Eight.Next
