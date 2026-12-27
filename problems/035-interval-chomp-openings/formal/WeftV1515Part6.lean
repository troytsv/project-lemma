import WeftV1515Data
namespace Interval.Rotor.Weft.V1515
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt7 := maincheck coord 15 15 (spot 8 5) (B15 8) (B15 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 318 = true := by decide +kernel
private def sAt7 := subcheck coord 15 15 (spot 8 5) (B15 8) (B15 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 520 = true := by decide +kernel
private theorem sAt7From2080 : every (fun i => sAt7 (2080+i)) 520 = true := by decide +kernel
private theorem sAt7From2600 : every (fun i => sAt7 (2600+i)) 395 = true := by decide +kernel
theorem o7 : test 15 15 B15 B15 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 2600 395 (@stitch sAt7 2080 520 (@stitch sAt7 1560 520 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560) sAt7From2080) sAt7From2600)⟩,(@stitch mAt7 640 318 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640)⟩
  decide +kernel
private def mAt8 := maincheck coord 15 15 (spot 9 5) (B15 9) (B15 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 253 = true := by decide +kernel
private def sAt8 := subcheck coord 15 15 (spot 9 5) (B15 9) (B15 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 520 = true := by decide +kernel
private theorem sAt8From2600 : every (fun i => sAt8 (2600+i)) 190 = true := by decide +kernel
theorem o8 : test 15 15 B15 B15 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 2600 190 (@stitch sAt8 2080 520 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080) sAt8From2600)⟩,(@stitch mAt8 640 253 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1515
