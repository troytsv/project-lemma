import TinyFiveSevenV0404S0
import TinyFiveSevenV0404S1
import TinyFiveSevenV0404S2
import TinyFiveSevenV0404S3
namespace Interval.Rotor.Seven.V0404
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem done : Done model 4 4 B04 B04 3 4 := by
  refine ⟨R,J,?_,(@upto 27 (node model 4 4 B04 B04 R J) (@upto 26 (node model 4 4 B04 B04 R J) (@upto 25 (node model 4 4 B04 B04 R J) (@upto 24 (node model 4 4 B04 B04 R J) (@upto 23 (node model 4 4 B04 B04 R J) (@upto 22 (node model 4 4 B04 B04 R J) (@upto 21 (node model 4 4 B04 B04 R J) (@upto 20 (node model 4 4 B04 B04 R J) (@upto 19 (node model 4 4 B04 B04 R J) (@upto 18 (node model 4 4 B04 B04 R J) (@upto 17 (node model 4 4 B04 B04 R J) (@upto 16 (node model 4 4 B04 B04 R J) (@upto 15 (node model 4 4 B04 B04 R J) (@upto 14 (node model 4 4 B04 B04 R J) (@upto 13 (node model 4 4 B04 B04 R J) (@upto 12 (node model 4 4 B04 B04 R J) (@upto 11 (node model 4 4 B04 B04 R J) (@upto 10 (node model 4 4 B04 B04 R J) (@upto 9 (node model 4 4 B04 B04 R J) (@upto 8 (node model 4 4 B04 B04 R J) (@upto 7 (node model 4 4 B04 B04 R J) (@upto 6 (node model 4 4 B04 B04 R J) (@upto 5 (node model 4 4 B04 B04 R J) (@upto 4 (node model 4 4 B04 B04 R J) (@upto 3 (node model 4 4 B04 B04 R J) (@upto 2 (node model 4 4 B04 B04 R J) (@upto 1 (node model 4 4 B04 B04 R J) (@upto 0 (node model 4 4 B04 B04 R J) (@base (node model 4 4 B04 B04 R J)) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27)⟩
  decide +kernel
#print axioms done
end Interval.Rotor.Seven.V0404
