import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt12 := maincheck coord 15 14 (spot 13 5) (B15 13) (B14 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 320 = true := by decide +kernel
private theorem mAt12From960 : every (fun i => mAt12 (960+i)) 320 = true := by decide +kernel
private theorem mAt12From1280 : every (fun i => mAt12 (1280+i)) 218 = true := by decide +kernel
private def sAt12 := subcheck coord 15 14 (spot 13 5) (B15 13) (B14 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 448 = true := by decide +kernel
theorem o12 : test 15 14 B15 B14 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 520 448 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520)⟩,(@stitch mAt12 1280 218 (@stitch mAt12 960 320 (@stitch mAt12 640 320 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640) mAt12From960) mAt12From1280)⟩
  decide +kernel
private def mAt13 := maincheck coord 15 14 (spot 14 5) (B15 14) (B14 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 320 = true := by decide +kernel
private theorem mAt13From320 : every (fun i => mAt13 (320+i)) 320 = true := by decide +kernel
private theorem mAt13From640 : every (fun i => mAt13 (640+i)) 320 = true := by decide +kernel
private theorem mAt13From960 : every (fun i => mAt13 (960+i)) 320 = true := by decide +kernel
private theorem mAt13From1280 : every (fun i => mAt13 (1280+i)) 242 = true := by decide +kernel
private def sAt13 := subcheck coord 15 14 (spot 14 5) (B15 14) (B14 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 475 = true := by decide +kernel
theorem o13 : test 15 14 B15 B14 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 520 475 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520)⟩,(@stitch mAt13 1280 242 (@stitch mAt13 960 320 (@stitch mAt13 640 320 (@stitch mAt13 320 320 (@stitch mAt13 0 320 (show every mAt13 0 = true from rfl) mAt13From0) mAt13From320) mAt13From640) mAt13From960) mAt13From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
