import TiltLastFlow
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem headerCell (p q w : Bool) {b r l : Nat}
    (z : (r,b) ∈ CrestPass.rim) (u : b≤1)
    (o : (l+b+space p+space q+space w)%2=0) :
    (openAt ⟨p,true,false,false⟩ ⟨q,true,false,true⟩ ⟨w,true,true,true⟩ r,l%2,w) ∈ Tilt.states := by
  simp [CrestPass.rim] at z
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try omega
  all_goals
    cases p <;> cases q <;> cases w <;> simp [space] at o
    all_goals first | rw [show l%2=0 by omega] | rw [show l%2=1 by omega]
    all_goals decide +kernel
end
end Screen.Coast.Wet
