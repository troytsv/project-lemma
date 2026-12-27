import TinySixEvenDataV1515
import TinySixEvenV1515Stage1
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixEven
open Verify
namespace V1515
theorem ok30 : node model 15 15 B15 B15 R J 30 := by unfold node; decide +kernel
theorem ok31 : node model 15 15 B15 B15 R J 31 := by unfold node; decide +kernel
theorem ok32 : node model 15 15 B15 B15 R J 32 := by unfold node; decide +kernel
theorem ok33 : node model 15 15 B15 B15 R J 33 := by unfold node; decide +kernel
theorem ok34 : node model 15 15 B15 B15 R J 34 := by unfold node; decide +kernel
theorem ok35 : node model 15 15 B15 B15 R J 35 := by unfold node; decide +kernel
theorem ok36 : node model 15 15 B15 B15 R J 36 := by unfold node; decide +kernel
theorem ok37 : node model 15 15 B15 B15 R J 37 := by unfold node; decide +kernel
theorem ok38 : node model 15 15 B15 B15 R J 38 := by unfold node; decide +kernel
theorem ok39 : node model 15 15 B15 B15 R J 39 := by unfold node; decide +kernel
theorem ok40 : node model 15 15 B15 B15 R J 40 := by unfold node; decide +kernel
theorem ok41 : node model 15 15 B15 B15 R J 41 := by unfold node; decide +kernel
theorem ok42 : node model 15 15 B15 B15 R J 42 := by unfold node; decide +kernel
theorem ok43 : node model 15 15 B15 B15 R J 43 := by unfold node; decide +kernel
theorem ok44 : node model 15 15 B15 B15 R J 44 := by unfold node; decide +kernel
theorem ok45 : node model 15 15 B15 B15 R J 45 := by unfold node; decide +kernel
theorem ok46 : node model 15 15 B15 B15 R J 46 := by unfold node; decide +kernel
theorem ok47 : node model 15 15 B15 B15 R J 47 := by unfold node; decide +kernel
theorem ok48 : node model 15 15 B15 B15 R J 48 := by unfold node; decide +kernel
theorem ok49 : node model 15 15 B15 B15 R J 49 := by unfold node; decide +kernel
theorem ok50 : node model 15 15 B15 B15 R J 50 := by unfold node; decide +kernel
theorem ok51 : node model 15 15 B15 B15 R J 51 := by unfold node; decide +kernel
theorem ok52 : node model 15 15 B15 B15 R J 52 := by unfold node; decide +kernel
theorem ok53 : node model 15 15 B15 B15 R J 53 := by unfold node; decide +kernel
theorem ok54 : node model 15 15 B15 B15 R J 54 := by unfold node; decide +kernel
theorem ok55 : node model 15 15 B15 B15 R J 55 := by unfold node; decide +kernel
theorem done : Done model 15 15 B15 B15 4 5 := by
  refine ⟨R,J,?_,(@upto 55 (node model 15 15 B15 B15 R J) (@upto 54 (node model 15 15 B15 B15 R J) (@upto 53 (node model 15 15 B15 B15 R J) (@upto 52 (node model 15 15 B15 B15 R J) (@upto 51 (node model 15 15 B15 B15 R J) (@upto 50 (node model 15 15 B15 B15 R J) (@upto 49 (node model 15 15 B15 B15 R J) (@upto 48 (node model 15 15 B15 B15 R J) (@upto 47 (node model 15 15 B15 B15 R J) (@upto 46 (node model 15 15 B15 B15 R J) (@upto 45 (node model 15 15 B15 B15 R J) (@upto 44 (node model 15 15 B15 B15 R J) (@upto 43 (node model 15 15 B15 B15 R J) (@upto 42 (node model 15 15 B15 B15 R J) (@upto 41 (node model 15 15 B15 B15 R J) (@upto 40 (node model 15 15 B15 B15 R J) (@upto 39 (node model 15 15 B15 B15 R J) (@upto 38 (node model 15 15 B15 B15 R J) (@upto 37 (node model 15 15 B15 B15 R J) (@upto 36 (node model 15 15 B15 B15 R J) (@upto 35 (node model 15 15 B15 B15 R J) (@upto 34 (node model 15 15 B15 B15 R J) (@upto 33 (node model 15 15 B15 B15 R J) (@upto 32 (node model 15 15 B15 B15 R J) (@upto 31 (node model 15 15 B15 B15 R J) (@upto 30 (node model 15 15 B15 B15 R J) (@upto 29 (node model 15 15 B15 B15 R J) (@upto 28 (node model 15 15 B15 B15 R J) (@upto 27 (node model 15 15 B15 B15 R J) (@upto 26 (node model 15 15 B15 B15 R J) (@upto 25 (node model 15 15 B15 B15 R J) (@upto 24 (node model 15 15 B15 B15 R J) (@upto 23 (node model 15 15 B15 B15 R J) (@upto 22 (node model 15 15 B15 B15 R J) (@upto 21 (node model 15 15 B15 B15 R J) (@upto 20 (node model 15 15 B15 B15 R J) (@upto 19 (node model 15 15 B15 B15 R J) (@upto 18 (node model 15 15 B15 B15 R J) (@upto 17 (node model 15 15 B15 B15 R J) (@upto 16 (node model 15 15 B15 B15 R J) (@upto 15 (node model 15 15 B15 B15 R J) (@upto 14 (node model 15 15 B15 B15 R J) (@upto 13 (node model 15 15 B15 B15 R J) (@upto 12 (node model 15 15 B15 B15 R J) (@upto 11 (node model 15 15 B15 B15 R J) (@upto 10 (node model 15 15 B15 B15 R J) (@upto 9 (node model 15 15 B15 B15 R J) (@upto 8 (node model 15 15 B15 B15 R J) (@upto 7 (node model 15 15 B15 B15 R J) (@upto 6 (node model 15 15 B15 B15 R J) (@upto 5 (node model 15 15 B15 B15 R J) (@upto 4 (node model 15 15 B15 B15 R J) (@upto 3 (node model 15 15 B15 B15 R J) (@upto 2 (node model 15 15 B15 B15 R J) (@upto 1 (node model 15 15 B15 B15 R J) (@upto 0 (node model 15 15 B15 B15 R J) (@base (node model 15 15 B15 B15 R J)) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28) ok29) ok30) ok31) ok32) ok33) ok34) ok35) ok36) ok37) ok38) ok39) ok40) ok41) ok42) ok43) ok44) ok45) ok46) ok47) ok48) ok49) ok50) ok51) ok52) ok53) ok54) ok55)⟩
  decide +kernel
#print axioms done
end V1515
end Interval.Rotor.SixEven
