import TinyNineV0302Data
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0302
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem ok14 : node model 3 2 B03 B02 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 3 2 B03 B02 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 3 2 B03 B02 R J 16 := by unfold node; decide +kernel
theorem ok17 : node model 3 2 B03 B02 R J 17 := by unfold node; decide +kernel
theorem ok18 : node model 3 2 B03 B02 R J 18 := by unfold node; decide +kernel
end Interval.Crank.Nine.V0302
