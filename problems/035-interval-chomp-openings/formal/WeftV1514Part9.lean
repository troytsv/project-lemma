import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt18 := maincheck coord 15 14 (spot 19 5) (B15 19) (B14 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 320 = true := by decide +kernel
private theorem mAt18From640 : every (fun i => mAt18 (640+i)) 320 = true := by decide +kernel
private theorem mAt18From960 : every (fun i => mAt18 (960+i)) 320 = true := by decide +kernel
private theorem mAt18From1280 : every (fun i => mAt18 (1280+i)) 120 = true := by decide +kernel
private def sAt18 := subcheck coord 15 14 (spot 19 5) (B15 19) (B14 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 301 = true := by decide +kernel
theorem o18 : test 15 14 B15 B14 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 520 301 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520)⟩,(@stitch mAt18 1280 120 (@stitch mAt18 960 320 (@stitch mAt18 640 320 (@stitch mAt18 320 320 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320) mAt18From640) mAt18From960) mAt18From1280)⟩
  decide +kernel
private def mAt19 := maincheck coord 15 14 (spot 20 5) (B15 20) (B14 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 320 = true := by decide +kernel
private theorem mAt19From320 : every (fun i => mAt19 (320+i)) 320 = true := by decide +kernel
private theorem mAt19From640 : every (fun i => mAt19 (640+i)) 320 = true := by decide +kernel
private theorem mAt19From960 : every (fun i => mAt19 (960+i)) 320 = true := by decide +kernel
private theorem mAt19From1280 : every (fun i => mAt19 (1280+i)) 1 = true := by decide +kernel
private def sAt19 := subcheck coord 15 14 (spot 20 5) (B15 20) (B14 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 520 = true := by decide +kernel
private theorem sAt19From520 : every (fun i => sAt19 (520+i)) 155 = true := by decide +kernel
theorem o19 : test 15 14 B15 B14 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 520 155 (@stitch sAt19 0 520 (show every sAt19 0 = true from rfl) sAt19From0) sAt19From520)⟩,(@stitch mAt19 1280 1 (@stitch mAt19 960 320 (@stitch mAt19 640 320 (@stitch mAt19 320 320 (@stitch mAt19 0 320 (show every mAt19 0 = true from rfl) mAt19From0) mAt19From320) mAt19From640) mAt19From960) mAt19From1280)⟩
  decide +kernel
private def mAt20 := maincheck coord 15 14 (spot 21 5) (B15 21) (B14 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 320 = true := by decide +kernel
private theorem mAt20From640 : every (fun i => mAt20 (640+i)) 320 = true := by decide +kernel
private theorem mAt20From960 : every (fun i => mAt20 (960+i)) 120 = true := by decide +kernel
private def sAt20 := subcheck coord 15 14 (spot 21 5) (B15 21) (B14 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 520 = true := by decide +kernel
private theorem sAt20From520 : every (fun i => sAt20 (520+i)) 45 = true := by decide +kernel
theorem o20 : test 15 14 B15 B14 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 520 45 (@stitch sAt20 0 520 (show every sAt20 0 = true from rfl) sAt20From0) sAt20From520)⟩,(@stitch mAt20 960 120 (@stitch mAt20 640 320 (@stitch mAt20 320 320 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320) mAt20From640) mAt20From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
