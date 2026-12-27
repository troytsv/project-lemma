import WeftV1415Data
namespace Interval.Rotor.Weft.V1415
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt8 := maincheck coord 14 15 (spot 9 5) (B14 9) (B14 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 37 = true := by decide +kernel
private def sAt8 := subcheck coord 14 15 (spot 9 5) (B14 9) (B14 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 520 = true := by decide +kernel
private theorem sAt8From2600 : every (fun i => sAt8 (2600+i)) 14 = true := by decide +kernel
theorem o8 : test 14 15 B14 B14 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 2600 14 (@stitch sAt8 2080 520 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080) sAt8From2600)⟩,(@stitch mAt8 320 37 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320)⟩
  decide +kernel
private def mAt9 := maincheck coord 14 15 (spot 10 5) (B14 10) (B14 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 22 = true := by decide +kernel
private def sAt9 := subcheck coord 14 15 (spot 10 5) (B14 10) (B14 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 520 = true := by decide +kernel
private theorem sAt9From1560 : every (fun i => sAt9 (1560+i)) 520 = true := by decide +kernel
private theorem sAt9From2080 : every (fun i => sAt9 (2080+i)) 461 = true := by decide +kernel
theorem o9 : test 14 15 B14 B14 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 2080 461 (@stitch sAt9 1560 520 (@stitch sAt9 1040 520 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040) sAt9From1560) sAt9From2080)⟩,(@stitch mAt9 320 22 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320)⟩
  decide +kernel
private def mAt10 := maincheck coord 14 15 (spot 11 5) (B14 11) (B14 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private def sAt10 := subcheck coord 14 15 (spot 11 5) (B14 11) (B14 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 520 = true := by decide +kernel
private theorem sAt10From2080 : every (fun i => sAt10 (2080+i)) 350 = true := by decide +kernel
theorem o10 : test 14 15 B14 B14 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 2080 350 (@stitch sAt10 1560 520 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560) sAt10From2080)⟩,(@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0)⟩
  decide +kernel
end Interval.Rotor.Weft.V1415
