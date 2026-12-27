import GapPassLakeBand
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
theorem bigFour (s : Bounds a c k m) (l:6≤i) (u:i≤m-2) (e:i%2=0)
    (f:Room a c (3*a) P) (q:∀ t,t<a → (P (3*a+t) ↔ t≠4 ∧ t≠k+i))
    (cap:∀ z,4*a≤z → (P z ↔ z=4*a+1 ∨ 4*a+k+5≤z ∧ z<4*a+k+i)) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have rail: Rail a c k P:=by
    refine ⟨f,(q 0 (by omega)).mpr (by omega),(q _ (by omega)).mpr (by omega),
      (cap _ (by omega)).mpr (.inl rfl),?_⟩
    intro z h t;have :=(cap z t).mp h;omega
  refine Bay.large s ⟨rail,fun _ _ t=>q _ t,?_⟩ l u e ?_
  · unfold hs
    rw [grow _ (by omega),bit1 (show hole a P a by intro p;have :=(cap _ (by omega)).mp p;omega),
      Incline.double (i:=4) (x:=k+i) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro t l u;rw [CrestPass.hole,q _ u];omega)]
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+5) (by omega) (by omega),pop0 (r:=4*a+k+5)
    (by intro z l u p;have :=(cap _ (by omega)).mp p;omega),
    Rim.popAdd _ (j:=4*a+k+i) (by omega) (by omega),
    popfull (by intro z b d;exact (cap _ (by omega)).mpr (.inr ⟨b,d⟩)),
    pop0 (by intro z l u p;have :=(cap _ (by omega)).mp p;omega)]
  omega

#check bigFour
#print axioms bigFour
end
end Screen.DuoPass.FifthHigh
