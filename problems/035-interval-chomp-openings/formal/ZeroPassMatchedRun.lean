import ZeroPassBend
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

namespace MatchHigh

def sign (j b x : Nat) : Joint :=
  if x=1 then behindH else
  if x=b then (if x=j then Profile.pair else Profile.first)
  else if x=j then behindH else solid

def phase (j b r : Nat) := if b≤r then 179 else if j≤r then 178 else 176

theorem start (_l : 3≤j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (u : b≤3+2*n+1) :
    openAt Profile.first solid (sign j b (3+2*n+1)) 7=phase j b (3+2*n) := by
  unfold sign phase
  repeat' first | omega | split | decide +kernel

theorem step (_l : 3≤j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (n : Nat) :
    stride (sign j b (3+2*n+2)) (sign j b (3+2*n+1)) (phase j b (3+2*n+2))
      =phase j b (3+2*n) := by
  unfold sign phase
  repeat' first | omega | split | decide +kernel

theorem read (l : 3≤j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (n : Nat)
    (f : ∀ t, 1≤t → t≤3+2*n → joint a k P t=sign j b t) :
    CrestRead.inside (joint a k P) ⟨true,true,true⟩ n (phase j b (3+2*n))=1 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),f _ (by omega) (by omega)]
    unfold sign phase
    repeat' first | omega | split | decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),show 3+2*(n+1)=3+2*n+2 by omega,step l v w e]
    exact ih (fun _ t u=>f _ t (by omega))

#print axioms read
end MatchHigh

end
end Screen.DuoPass.FifthHigh.ZeroRead
