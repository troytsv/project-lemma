import WeftV0909Data
namespace Interval.Rotor.Weft.V0909
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt9 := maincheck coord 9 9 (spot 10 5) (B09 10) (B09 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 320 = true := by decide +kernel
private theorem mAt9From640 : every (fun i => mAt9 (640+i)) 320 = true := by decide +kernel
private theorem mAt9From960 : every (fun i => mAt9 (960+i)) 229 = true := by decide +kernel
private def sAt9 := subcheck coord 9 9 (spot 10 5) (B09 10) (B09 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 520 = true := by decide +kernel
private theorem sAt9From1560 : every (fun i => sAt9 (1560+i)) 520 = true := by decide +kernel
private theorem sAt9From2080 : every (fun i => sAt9 (2080+i)) 520 = true := by decide +kernel
private theorem sAt9From2600 : every (fun i => sAt9 (2600+i)) 520 = true := by decide +kernel
private theorem sAt9From3120 : every (fun i => sAt9 (3120+i)) 520 = true := by decide +kernel
private theorem sAt9From3640 : every (fun i => sAt9 (3640+i)) 520 = true := by decide +kernel
private theorem sAt9From4160 : every (fun i => sAt9 (4160+i)) 212 = true := by decide +kernel
theorem o9 : test 9 9 B09 B09 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 4160 212 (@stitch sAt9 3640 520 (@stitch sAt9 3120 520 (@stitch sAt9 2600 520 (@stitch sAt9 2080 520 (@stitch sAt9 1560 520 (@stitch sAt9 1040 520 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040) sAt9From1560) sAt9From2080) sAt9From2600) sAt9From3120) sAt9From3640) sAt9From4160)⟩,(@stitch mAt9 960 229 (@stitch mAt9 640 320 (@stitch mAt9 320 320 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320) mAt9From640) mAt9From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V0909
