import CrestPassLakeBand
import ZeroPassHodd
import DuoPassWings
import GapPassWind
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


theorem leaves (s : Bounds a c k m) : Leaves a c k m :=
  ⟨fun h=>hOdd s h,fun h=>Wing.offEven s h,fun h=>GapPass.Wind.odd s h,fun h=>Lake.even s h⟩

theorem complete (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) : Tests a c r m := by
  have :=s.length;have :=s.cm;have :=s.em;have :=s.even
  exact highTests s h w (leaves ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,s.em,h,by omega⟩)

theorem outerHigh (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) :
    ∀ x, 4*a≤x → x<5*a+1 → active a m x → bare a c x →
    (D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)) →
    Loss a c off (clip (5*a) (duo a c (bare a c) x (outerMove a m x))) :=
  outer s h (complete s h w)

theorem innerHigh (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) :
    ∀ u v, joints m u v → ∀ x, 4*a≤x → x<5*a+1 → bandMove a m x → strand a m u v x →
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x))) :=
  inner s h (complete s h w)

#print axioms leaves
#print axioms outerHigh
#print axioms innerHigh

end
end Screen.DuoPass.FifthHigh
