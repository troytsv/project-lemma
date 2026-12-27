import WeftV0909Data
namespace Interval.Rotor.Weft.V0909
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt10 := maincheck coord 9 9 (spot 11 5) (B09 11) (B09 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 320 = true := by decide +kernel
private theorem mAt10From640 : every (fun i => mAt10 (640+i)) 320 = true := by decide +kernel
private theorem mAt10From960 : every (fun i => mAt10 (960+i)) 274 = true := by decide +kernel
private def sAt10 := subcheck coord 9 9 (spot 11 5) (B09 11) (B09 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 520 = true := by decide +kernel
private theorem sAt10From2080 : every (fun i => sAt10 (2080+i)) 520 = true := by decide +kernel
private theorem sAt10From2600 : every (fun i => sAt10 (2600+i)) 520 = true := by decide +kernel
private theorem sAt10From3120 : every (fun i => sAt10 (3120+i)) 520 = true := by decide +kernel
private theorem sAt10From3640 : every (fun i => sAt10 (3640+i)) 356 = true := by decide +kernel
theorem o10 : test 9 9 B09 B09 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 3640 356 (@stitch sAt10 3120 520 (@stitch sAt10 2600 520 (@stitch sAt10 2080 520 (@stitch sAt10 1560 520 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560) sAt10From2080) sAt10From2600) sAt10From3120) sAt10From3640)⟩,(@stitch mAt10 960 274 (@stitch mAt10 640 320 (@stitch mAt10 320 320 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320) mAt10From640) mAt10From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V0909
