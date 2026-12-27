import FanPassTip
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem proved (s : Size a c) : Pass a c where
  bare := bare s
  one := one s
  extended := extended s
  two := two s
  three := three s
  single := single s
  four := four s
  five := five s
  six := six s
  tip := tip s

#print axioms proved
end
end Rim.Fans
