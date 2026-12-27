import WeftV0809Data
namespace Interval.Rotor.Weft.V0809
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt7 := maincheck coord 8 9 (spot 8 5) (B08 8) (B08 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 242 = true := by decide +kernel
private def sAt7 := subcheck coord 8 9 (spot 8 5) (B08 8) (B08 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 463 = true := by decide +kernel
theorem o7 : test 8 9 B08 B08 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 1560 463 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560)⟩,(@stitch mAt7 0 242 (show every mAt7 0 = true from rfl) mAt7From0)⟩
  decide +kernel
private def mAt8 := maincheck coord 8 9 (spot 9 5) (B08 9) (B08 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 294 = true := by decide +kernel
private def sAt8 := subcheck coord 8 9 (spot 9 5) (B08 9) (B08 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 520 = true := by decide +kernel
private theorem sAt8From2080 : every (fun i => sAt8 (2080+i)) 271 = true := by decide +kernel
theorem o8 : test 8 9 B08 B08 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 2080 271 (@stitch sAt8 1560 520 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560) sAt8From2080)⟩,(@stitch mAt8 0 294 (show every mAt8 0 = true from rfl) mAt8From0)⟩
  decide +kernel
private def mAt9 := maincheck coord 8 9 (spot 10 5) (B08 10) (B08 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 303 = true := by decide +kernel
private def sAt9 := subcheck coord 8 9 (spot 10 5) (B08 10) (B08 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 520 = true := by decide +kernel
private theorem sAt9From1560 : every (fun i => sAt9 (1560+i)) 520 = true := by decide +kernel
private theorem sAt9From2080 : every (fun i => sAt9 (2080+i)) 120 = true := by decide +kernel
theorem o9 : test 8 9 B08 B08 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 2080 120 (@stitch sAt9 1560 520 (@stitch sAt9 1040 520 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040) sAt9From1560) sAt9From2080)⟩,(@stitch mAt9 0 303 (show every mAt9 0 = true from rfl) mAt9From0)⟩
  decide +kernel
end Interval.Rotor.Weft.V0809
