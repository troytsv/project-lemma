import ZeroPassMatched
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Override


def sign (i j b x : Nat) : Joint :=
  if x≤2 ∨ x=i then behindH else
  if x=b then (if x=j then Profile.pair else Profile.first)
  else if x=j then behindH else solid

def phase (i j b r : Nat) := if b≤r then 179 else if j≤r then 178 else if i≤r then 176 else 178

theorem start (_l : 3≤i) (_r : i<j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (u : b≤3+2*n+1) :
    openAt Profile.first solid (sign i j b (3+2*n+1)) 7=phase i j b (3+2*n) := by
  unfold sign phase
  repeat' first | omega | split | decide +kernel

theorem step (_l : 3≤i) (_r : i<j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (n : Nat) :
    stride (sign i j b (3+2*n+2)) (sign i j b (3+2*n+1)) (phase i j b (3+2*n+2))
      =phase i j b (3+2*n) := by
  unfold sign phase
  repeat' first | omega | split | decide +kernel

theorem read (l : 3≤i) (r : i<j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (n : Nat)
    (f : ∀ t, 1≤t → t≤3+2*n → joint a k P t=sign i j b t) :
    CrestRead.inside (joint a k P) ⟨true,true,true⟩ n (phase i j b (3+2*n))=1 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),f _ (by omega) (by omega)]
    unfold sign phase
    repeat' first | omega | split | decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),show 3+2*(n+1)=3+2*n+2 by omega,step l r v w e]
    exact ih (fun _ t u=>f _ t (by omega))

#print axioms read

end Override
end
end Screen.DuoPass.Film
