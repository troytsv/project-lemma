import LeanSweep
import TinySixShortOddDataV1212
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixShortOdd
open Verify
namespace V1212
private def mAt7 := maincheck model 12 12 7 (B12 7) (B12 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 10 = true := by decide +kernel
private def sAt7 := subcheck model 12 12 7 (B12 7) (B12 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 520 = true := by decide +kernel
private theorem sAt7From2080 : every (fun i => sAt7 (2080+i)) 520 = true := by decide +kernel
private theorem sAt7From2600 : every (fun i => sAt7 (2600+i)) 520 = true := by decide +kernel
private theorem sAt7From3120 : every (fun i => sAt7 (3120+i)) 520 = true := by decide +kernel
private theorem sAt7From3640 : every (fun i => sAt7 (3640+i)) 520 = true := by decide +kernel
private theorem sAt7From4160 : every (fun i => sAt7 (4160+i)) 520 = true := by decide +kernel
private theorem sAt7From4680 : every (fun i => sAt7 (4680+i)) 183 = true := by decide +kernel
theorem ok7 : node model 12 12 B12 B12 R J 7 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 4680 183 (@stitch sAt7 4160 520 (@stitch sAt7 3640 520 (@stitch sAt7 3120 520 (@stitch sAt7 2600 520 (@stitch sAt7 2080 520 (@stitch sAt7 1560 520 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560) sAt7From2080) sAt7From2600) sAt7From3120) sAt7From3640) sAt7From4160) sAt7From4680)⟩,(@stitch mAt7 640 10 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640)⟩
  decide +kernel
end V1212
end Interval.Rotor.SixShortOdd
