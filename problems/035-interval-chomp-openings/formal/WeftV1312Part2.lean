import WeftV1312Data
namespace Interval.Rotor.Weft.V1312
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt7 := maincheck coord 13 12 (spot 8 5) (B13 8) (B12 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 99 = true := by decide +kernel
private def sAt7 := subcheck coord 13 12 (spot 8 5) (B13 8) (B12 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 438 = true := by decide +kernel
theorem o7 : test 13 12 B13 B12 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 520 438 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520)⟩,(@stitch mAt7 640 99 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640)⟩
  decide +kernel
private def mAt8 := maincheck coord 13 12 (spot 9 5) (B13 9) (B12 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 81 = true := by decide +kernel
private def sAt8 := subcheck coord 13 12 (spot 9 5) (B13 9) (B12 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 5 = true := by decide +kernel
theorem o8 : test 13 12 B13 B12 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 1040 5 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040)⟩,(@stitch mAt8 640 81 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640)⟩
  decide +kernel
private def mAt9 := maincheck coord 13 12 (spot 10 5) (B13 10) (B12 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 320 = true := by decide +kernel
private theorem mAt9From640 : every (fun i => mAt9 (640+i)) 84 = true := by decide +kernel
private def sAt9 := subcheck coord 13 12 (spot 10 5) (B13 10) (B12 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 416 = true := by decide +kernel
theorem o9 : test 13 12 B13 B12 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 520 416 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520)⟩,(@stitch mAt9 640 84 (@stitch mAt9 320 320 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320) mAt9From640)⟩
  decide +kernel
private def mAt10 := maincheck coord 13 12 (spot 11 5) (B13 11) (B12 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 320 = true := by decide +kernel
private theorem mAt10From640 : every (fun i => mAt10 (640+i)) 18 = true := by decide +kernel
private def sAt10 := subcheck coord 13 12 (spot 11 5) (B13 11) (B12 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 499 = true := by decide +kernel
theorem o10 : test 13 12 B13 B12 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 520 499 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520)⟩,(@stitch mAt10 640 18 (@stitch mAt10 320 320 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320) mAt10From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1312
