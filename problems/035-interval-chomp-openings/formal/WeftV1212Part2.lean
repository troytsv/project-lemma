import WeftV1212Data
namespace Interval.Rotor.Weft.V1212
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt6 := maincheck coord 12 12 (spot 7 5) (B12 7) (B12 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 95 = true := by decide +kernel
private def sAt6 := subcheck coord 12 12 (spot 7 5) (B12 7) (B12 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 203 = true := by decide +kernel
theorem o6 : test 12 12 B12 B12 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 1560 203 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560)⟩,(@stitch mAt6 640 95 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640)⟩
  decide +kernel
private def mAt7 := maincheck coord 12 12 (spot 8 5) (B12 8) (B12 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 136 = true := by decide +kernel
private def sAt7 := subcheck coord 12 12 (spot 8 5) (B12 8) (B12 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 311 = true := by decide +kernel
theorem o7 : test 12 12 B12 B12 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 1560 311 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560)⟩,(@stitch mAt7 640 136 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640)⟩
  decide +kernel
private def mAt8 := maincheck coord 12 12 (spot 9 5) (B12 9) (B12 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 68 = true := by decide +kernel
private def sAt8 := subcheck coord 12 12 (spot 9 5) (B12 9) (B12 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 520 = true := by decide +kernel
private theorem sAt8From1040 : every (fun i => sAt8 (1040+i)) 520 = true := by decide +kernel
private theorem sAt8From1560 : every (fun i => sAt8 (1560+i)) 340 = true := by decide +kernel
theorem o8 : test 12 12 B12 B12 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 1560 340 (@stitch sAt8 1040 520 (@stitch sAt8 520 520 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520) sAt8From1040) sAt8From1560)⟩,(@stitch mAt8 640 68 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1212
