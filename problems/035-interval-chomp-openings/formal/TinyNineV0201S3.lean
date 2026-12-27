import TinyNineV0201Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0201
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok25 : node model 2 1 B02 B01 R J 25 := by unfold node; decide +kernel
theorem ok26 : node model 2 1 B02 B01 R J 26 := by unfold node; decide +kernel
theorem ok27 : node model 2 1 B02 B01 R J 27 := by unfold node; decide +kernel
theorem ok28 : node model 2 1 B02 B01 R J 28 := by unfold node; decide +kernel
theorem ok29 : node model 2 1 B02 B01 R J 29 := by unfold node; decide +kernel
theorem ok30 : node model 2 1 B02 B01 R J 30 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0201
