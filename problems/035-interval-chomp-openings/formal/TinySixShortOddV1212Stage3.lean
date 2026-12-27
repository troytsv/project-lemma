import LeanSweep
import TinySixShortOddDataV1212
import TinySixShortOddV1212Stage1
import TinySixShortOddV1212Stage2
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixShortOdd
open Verify
namespace V1212
private def mAt8 := maincheck model 12 12 8 (B12 8) (B12 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 320 = true := by decide +kernel
private theorem mAt8From960 : every (fun i => mAt8 (960+i)) 83 = true := by decide +kernel
private def sAt8 := subcheck model 12 12 8 (B12 8) (B12 8) (R (norm model 8)) (R (norm model 9)) (J 8)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 520 = true := by decide +kernel
private theorem sAt8From2600 : every (fun i => sAt8 (2600+i)) 520 = true := by decide +kernel
private theorem sAt8From3120 : every (fun i => sAt8 (3120+i)) 520 = true := by decide +kernel
private theorem sAt8From3640 : every (fun i => sAt8 (3640+i)) 520 = true := by decide +kernel
private theorem sAt8From4160 : every (fun i => sAt8 (4160+i)) 520 = true := by decide +kernel
private theorem sAt8From4680 : every (fun i => sAt8 (4680+i)) 520 = true := by decide +kernel
private theorem sAt8From5200 : every (fun i => sAt8 (5200+i)) 520 = true := by decide +kernel
private theorem sAt8From5720 : every (fun i => sAt8 (5720+i)) 520 = true := by decide +kernel
private theorem sAt8From6240 : every (fun i => sAt8 (6240+i)) 520 = true := by decide +kernel
private theorem sAt8From6760 : every (fun i => sAt8 (6760+i)) 520 = true := by decide +kernel
private theorem sAt8From7280 : every (fun i => sAt8 (7280+i)) 372 = true := by decide +kernel
theorem ok8 : node model 12 12 B12 B12 R J 8 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 7280 372 (@stitch sAt8 6760 520 (@stitch sAt8 6240 520 (@stitch sAt8 5720 520 (@stitch sAt8 5200 520 (@stitch sAt8 4680 520 (@stitch sAt8 4160 520 (@stitch sAt8 3640 520 (@stitch sAt8 3120 520 (@stitch sAt8 2600 520 (@stitch sAt8 2080 520 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080) sAt8From2600) sAt8From3120) sAt8From3640) sAt8From4160) sAt8From4680) sAt8From5200) sAt8From5720) sAt8From6240) sAt8From6760) sAt8From7280)⟩,(@stitch mAt8 960 83 (@stitch mAt8 640 320 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640) mAt8From960)⟩
  decide +kernel
theorem ok9 : node model 12 12 B12 B12 R J 9 := by unfold node; decide +kernel
theorem ok10 : node model 12 12 B12 B12 R J 10 := by unfold node; decide +kernel
theorem ok11 : node model 12 12 B12 B12 R J 11 := by unfold node; decide +kernel
theorem ok12 : node model 12 12 B12 B12 R J 12 := by unfold node; decide +kernel
theorem ok13 : node model 12 12 B12 B12 R J 13 := by unfold node; decide +kernel
theorem ok14 : node model 12 12 B12 B12 R J 14 := by unfold node; decide +kernel
theorem ok15 : node model 12 12 B12 B12 R J 15 := by unfold node; decide +kernel
theorem ok16 : node model 12 12 B12 B12 R J 16 := by unfold node; decide +kernel
theorem done : Done model 12 12 B12 B12 4 5 := by
  refine ⟨R,J,?_,(@upto 16 (node model 12 12 B12 B12 R J) (@upto 15 (node model 12 12 B12 B12 R J) (@upto 14 (node model 12 12 B12 B12 R J) (@upto 13 (node model 12 12 B12 B12 R J) (@upto 12 (node model 12 12 B12 B12 R J) (@upto 11 (node model 12 12 B12 B12 R J) (@upto 10 (node model 12 12 B12 B12 R J) (@upto 9 (node model 12 12 B12 B12 R J) (@upto 8 (node model 12 12 B12 B12 R J) (@upto 7 (node model 12 12 B12 B12 R J) (@upto 6 (node model 12 12 B12 B12 R J) (@upto 5 (node model 12 12 B12 B12 R J) (@upto 4 (node model 12 12 B12 B12 R J) (@upto 3 (node model 12 12 B12 B12 R J) (@upto 2 (node model 12 12 B12 B12 R J) (@upto 1 (node model 12 12 B12 B12 R J) (@upto 0 (node model 12 12 B12 B12 R J) (@base (node model 12 12 B12 B12 R J)) ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16)⟩
  decide +kernel
#print axioms done
end V1212
end Interval.Rotor.SixShortOdd
