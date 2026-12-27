import TinyNineV0607S0
import TinyNineV0607S1
import TinyNineV0607S2
import TinyNineV0607S3
import TinyNineV0607S4
import TinyNineV0607S5
import TinyNineV0607S6
import TinyNineV0607S7
import TinyNineV0607S8
import TinyNineV0607S9
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine.V0607
open Interval.Rotor.Verify (Space Hop every subcheck base upto)
open Interval.Crank.Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem done : Done model 6 7 B06 B06 5 6 := by
  refine ⟨R,J,?_,(@upto 35 (node model 6 7 B06 B06 R J) (@upto 34 (node model 6 7 B06 B06 R J) (@upto 33 (node model 6 7 B06 B06 R J) (@upto 32 (node model 6 7 B06 B06 R J) (@upto 31 (node model 6 7 B06 B06 R J) (@upto 30 (node model 6 7 B06 B06 R J) (@upto 29 (node model 6 7 B06 B06 R J) (@upto 28 (node model 6 7 B06 B06 R J) (@upto 27 (node model 6 7 B06 B06 R J) (@upto 26 (node model 6 7 B06 B06 R J) (@upto 25 (node model 6 7 B06 B06 R J) (@upto 24 (node model 6 7 B06 B06 R J) (@upto 23 (node model 6 7 B06 B06 R J) (@upto 22 (node model 6 7 B06 B06 R J) (@upto 21 (node model 6 7 B06 B06 R J) (@upto 20 (node model 6 7 B06 B06 R J) (@upto 19 (node model 6 7 B06 B06 R J) (@upto 18 (node model 6 7 B06 B06 R J) (@upto 17 (node model 6 7 B06 B06 R J) (@upto 16 (node model 6 7 B06 B06 R J) (@upto 15 (node model 6 7 B06 B06 R J) (@upto 14 (node model 6 7 B06 B06 R J) (@upto 13 (node model 6 7 B06 B06 R J) (@upto 12 (node model 6 7 B06 B06 R J) (@upto 11 (node model 6 7 B06 B06 R J) (@upto 10 (node model 6 7 B06 B06 R J) (@upto 9 (node model 6 7 B06 B06 R J) (@upto 8 (node model 6 7 B06 B06 R J) (@upto 7 (node model 6 7 B06 B06 R J) (@upto 6 (node model 6 7 B06 B06 R J) (@upto 5 (node model 6 7 B06 B06 R J) (@upto 4 (node model 6 7 B06 B06 R J) (@upto 3 (node model 6 7 B06 B06 R J) (@upto 2 (node model 6 7 B06 B06 R J) (@upto 1 (node model 6 7 B06 B06 R J) (@upto 0 (node model 6 7 B06 B06 R J) (@base (node model 6 7 B06 B06 R J)) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28) ok29) ok30) ok31) ok32) ok33) ok34) ok35)⟩
  decide +kernel
#print axioms done
end Interval.Crank.Nine.V0607
