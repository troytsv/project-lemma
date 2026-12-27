import WeftV1313Data
namespace Interval.Rotor.Weft.V1313
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt15 := maincheck coord 13 13 (spot 16 5) (B13 16) (B13 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 320 = true := by decide +kernel
private theorem mAt15From640 : every (fun i => mAt15 (640+i)) 320 = true := by decide +kernel
private theorem mAt15From960 : every (fun i => mAt15 (960+i)) 318 = true := by decide +kernel
private def sAt15 := subcheck coord 13 13 (spot 16 5) (B13 16) (B13 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 520 = true := by decide +kernel
private theorem sAt15From1560 : every (fun i => sAt15 (1560+i)) 520 = true := by decide +kernel
private theorem sAt15From2080 : every (fun i => sAt15 (2080+i)) 520 = true := by decide +kernel
private theorem sAt15From2600 : every (fun i => sAt15 (2600+i)) 520 = true := by decide +kernel
private theorem sAt15From3120 : every (fun i => sAt15 (3120+i)) 520 = true := by decide +kernel
private theorem sAt15From3640 : every (fun i => sAt15 (3640+i)) 520 = true := by decide +kernel
private theorem sAt15From4160 : every (fun i => sAt15 (4160+i)) 284 = true := by decide +kernel
theorem o15 : test 13 13 B13 B13 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 4160 284 (@stitch sAt15 3640 520 (@stitch sAt15 3120 520 (@stitch sAt15 2600 520 (@stitch sAt15 2080 520 (@stitch sAt15 1560 520 (@stitch sAt15 1040 520 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040) sAt15From1560) sAt15From2080) sAt15From2600) sAt15From3120) sAt15From3640) sAt15From4160)⟩,(@stitch mAt15 960 318 (@stitch mAt15 640 320 (@stitch mAt15 320 320 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320) mAt15From640) mAt15From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V1313
