import LeanSweep
import TinySixShortOddDataV1213
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Interval.Rotor.SixShortOdd
open Verify
namespace V1213
theorem ok0 : node model 12 13 B12 B12 R J 0 := by unfold node; decide +kernel
theorem ok1 : node model 12 13 B12 B12 R J 1 := by unfold node; decide +kernel
theorem ok2 : node model 12 13 B12 B12 R J 2 := by unfold node; decide +kernel
theorem ok3 : node model 12 13 B12 B12 R J 3 := by unfold node; decide +kernel
theorem ok4 : node model 12 13 B12 B12 R J 4 := by unfold node; decide +kernel
theorem ok5 : node model 12 13 B12 B12 R J 5 := by unfold node; decide +kernel
private def mAt6 := maincheck model 12 13 6 (B12 6) (B12 6) (R (norm model 6)) (R (norm model 7)) (J 6)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 242 = true := by decide +kernel
private def sAt6 := subcheck model 12 13 6 (B12 6) (B12 6) (R (norm model 6)) (R (norm model 7)) (J 6)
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
private theorem sAt6From5200 : every (fun i => sAt6 (5200+i)) 52 = true := by decide +kernel
theorem ok6 : node model 12 13 B12 B12 R J 6 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 5200 52 (@stitch sAt6 4680 520 (@stitch sAt6 4160 520 (@stitch sAt6 3640 520 (@stitch sAt6 3120 520 (@stitch sAt6 2600 520 (@stitch sAt6 2080 520 (@stitch sAt6 1560 520 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560) sAt6From2080) sAt6From2600) sAt6From3120) sAt6From3640) sAt6From4160) sAt6From4680) sAt6From5200)⟩,(@stitch mAt6 320 242 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320)⟩
  decide +kernel
private def mAt7 := maincheck model 12 13 7 (B12 7) (B12 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 66 = true := by decide +kernel
private def sAt7 := subcheck model 12 13 7 (B12 7) (B12 7) (R (norm model 7)) (R (norm model 8)) (J 7)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 520 = true := by decide +kernel
private theorem sAt7From2080 : every (fun i => sAt7 (2080+i)) 520 = true := by decide +kernel
private theorem sAt7From2600 : every (fun i => sAt7 (2600+i)) 520 = true := by decide +kernel
private theorem sAt7From3120 : every (fun i => sAt7 (3120+i)) 483 = true := by decide +kernel
theorem ok7 : node model 12 13 B12 B12 R J 7 := by
  unfold node gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 3120 483 (@stitch sAt7 2600 520 (@stitch sAt7 2080 520 (@stitch sAt7 1560 520 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560) sAt7From2080) sAt7From2600) sAt7From3120)⟩,(@stitch mAt7 320 66 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320)⟩
  decide +kernel
end V1213
end Interval.Rotor.SixShortOdd
