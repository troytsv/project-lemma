import EightHeadTowerNeed
import EightHeadTowerU
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem center (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4):Center a g where
  near r sh x l u:=by
    obtain ⟨t,h,rfl⟩:=sh
    exact ⟨_,upperBound h l u,take lo o hg r l u h⟩
  needed r sh i d:=by
    obtain ⟨t,h,rfl⟩:=sh
    obtain ⟨x,l,u,rfl⟩:=few lo o h d
    exact ⟨x,l,u,take lo o hg r l u h⟩
  far _ sh _ l u p:=uMay sh l u p
  drop _ sh nz:=uDrop sh nz
#print axioms center
end
end Interval.Eight.Tower
