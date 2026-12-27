import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt8 := maincheck coord 16 17 (spot 9 5) (B16 9) (B16 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 30 = true := by decide +kernel
private def sAt8 := subcheck coord 16 17 (spot 9 5) (B16 9) (B16 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 520 = true := by decide +kernel
private theorem sAt8From2600 : every (fun i => sAt8 (2600+i)) 520 = true := by decide +kernel
private theorem sAt8From3120 : every (fun i => sAt8 (3120+i)) 520 = true := by decide +kernel
private theorem sAt8From3640 : every (fun i => sAt8 (3640+i)) 69 = true := by decide +kernel
theorem o8 : test 16 17 B16 B16 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 3640 69 (@stitch sAt8 3120 520 (@stitch sAt8 2600 520 (@stitch sAt8 2080 520 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080) sAt8From2600) sAt8From3120) sAt8From3640)⟩,(@stitch mAt8 640 30 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640)⟩
  decide +kernel
private def mAt9 := maincheck coord 16 17 (spot 10 5) (B16 10) (B16 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 320 = true := by decide +kernel
private theorem mAt9From640 : every (fun i => mAt9 (640+i)) 1 = true := by decide +kernel
private def sAt9 := subcheck coord 16 17 (spot 10 5) (B16 10) (B16 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 520 = true := by decide +kernel
private theorem sAt9From1560 : every (fun i => sAt9 (1560+i)) 520 = true := by decide +kernel
private theorem sAt9From2080 : every (fun i => sAt9 (2080+i)) 520 = true := by decide +kernel
private theorem sAt9From2600 : every (fun i => sAt9 (2600+i)) 520 = true := by decide +kernel
private theorem sAt9From3120 : every (fun i => sAt9 (3120+i)) 354 = true := by decide +kernel
theorem o9 : test 16 17 B16 B16 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 3120 354 (@stitch sAt9 2600 520 (@stitch sAt9 2080 520 (@stitch sAt9 1560 520 (@stitch sAt9 1040 520 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040) sAt9From1560) sAt9From2080) sAt9From2600) sAt9From3120)⟩,(@stitch mAt9 640 1 (@stitch mAt9 320 320 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320) mAt9From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
