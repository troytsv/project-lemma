import LeanSweep
import TinySixShortOddDataV1212
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixShortOdd
open Verify
namespace V1212
theorem ok0 : node model 12 12 B12 B12 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 12 12 B12 B12 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 12 12 B12 B12 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 12 12 B12 B12 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 12 12 B12 B12 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 12 12 B12 B12 R J 5 := by unfold node; decide +kernel
private def mAt6 := maincheck model 12 12 6 (B12 6) (B12 6) (R (norm model 6)) (R (norm model 7)) (J 6)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 320 = true := by decide +kernel
private theorem mAt6From960 : every (fun i => mAt6 (960+i)) 83 = true := by decide +kernel
private def sAt6 := subcheck model 12 12 6 (B12 6) (B12 6) (R (norm model 6)) (R (norm model 7)) (J 6)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 520 = true := by decide +kernel
private theorem sAt6From2080 : every (fun i => sAt6 (2080+i)) 520 = true := by decide +kernel
private theorem sAt6From2600 : every (fun i => sAt6 (2600+i)) 520 = true := by decide +kernel
private theorem sAt6From3120 : every (fun i => sAt6 (3120+i)) 520 = true := by decide +kernel
private theorem sAt6From3640 : every (fun i => sAt6 (3640+i)) 520 = true := by decide +kernel
private theorem sAt6From4160 : every (fun i => sAt6 (4160+i)) 520 = true := by decide +kernel
private theorem sAt6From4680 : every (fun i => sAt6 (4680+i)) 520 = true := by decide +kernel
private theorem sAt6From5200 : every (fun i => sAt6 (5200+i)) 520 = true := by decide +kernel
private theorem sAt6From5720 : every (fun i => sAt6 (5720+i)) 520 = true := by decide +kernel
private theorem sAt6From6240 : every (fun i => sAt6 (6240+i)) 520 = true := by decide +kernel
private theorem sAt6From6760 : every (fun i => sAt6 (6760+i)) 520 = true := by decide +kernel
private theorem sAt6From7280 : every (fun i => sAt6 (7280+i)) 372 = true := by decide +kernel
theorem ok6 : node model 12 12 B12 B12 R J 6 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 7280 372 (@stitch sAt6 6760 520 (@stitch sAt6 6240 520 (@stitch sAt6 5720 520 (@stitch sAt6 5200 520 (@stitch sAt6 4680 520 (@stitch sAt6 4160 520 (@stitch sAt6 3640 520 (@stitch sAt6 3120 520 (@stitch sAt6 2600 520 (@stitch sAt6 2080 520 (@stitch sAt6 1560 520 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560) sAt6From2080) sAt6From2600) sAt6From3120) sAt6From3640) sAt6From4160) sAt6From4680) sAt6From5200) sAt6From5720) sAt6From6240) sAt6From6760) sAt6From7280)⟩,(@stitch mAt6 960 83 (@stitch mAt6 640 320 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640) mAt6From960)⟩
  decide +kernel
end V1212
end Interval.Rotor.SixShortOdd
