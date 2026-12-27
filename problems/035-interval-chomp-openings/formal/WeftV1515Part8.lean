import WeftV1515Data
namespace Interval.Rotor.Weft.V1515
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt11 := maincheck coord 15 15 (spot 12 5) (B15 12) (B15 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 320 = true := by decide +kernel
private theorem mAt11From640 : every (fun i => mAt11 (640+i)) 43 = true := by decide +kernel
private def sAt11 := subcheck coord 15 15 (spot 12 5) (B15 12) (B15 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 520 = true := by decide +kernel
private theorem sAt11From1040 : every (fun i => sAt11 (1040+i)) 520 = true := by decide +kernel
private theorem sAt11From1560 : every (fun i => sAt11 (1560+i)) 430 = true := by decide +kernel
theorem o11 : test 15 15 B15 B15 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 1560 430 (@stitch sAt11 1040 520 (@stitch sAt11 520 520 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520) sAt11From1040) sAt11From1560)⟩,(@stitch mAt11 640 43 (@stitch mAt11 320 320 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320) mAt11From640)⟩
  decide +kernel
private def mAt12 := maincheck coord 15 15 (spot 13 5) (B15 13) (B15 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 20 = true := by decide +kernel
private def sAt12 := subcheck coord 15 15 (spot 13 5) (B15 13) (B15 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 376 = true := by decide +kernel
theorem o12 : test 15 15 B15 B15 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 1560 376 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560)⟩,(@stitch mAt12 640 20 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640)⟩
  decide +kernel
private def mAt13 := maincheck coord 15 15 (spot 14 5) (B15 14) (B15 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 12 = true := by decide +kernel
private def sAt13 := subcheck coord 15 15 (spot 14 5) (B15 14) (B15 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 520 = true := by decide +kernel
private theorem sAt13From1560 : every (fun i => sAt13 (1560+i)) 355 = true := by decide +kernel
theorem o13 : test 15 15 B15 B15 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 1560 355 (@stitch sAt13 1040 520 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040) sAt13From1560)⟩,(@stitch mAt13 640 12 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1515
