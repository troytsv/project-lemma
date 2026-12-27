import WeftV1312Data
namespace Interval.Rotor.Weft.V1312
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt18 := maincheck coord 13 12 (spot 19 5) (B13 19) (B12 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 320 = true := by decide +kernel
private theorem mAt18From640 : every (fun i => mAt18 (640+i)) 203 = true := by decide +kernel
private def sAt18 := subcheck coord 13 12 (spot 19 5) (B13 19) (B12 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 520 = true := by decide +kernel
private theorem sAt18From1560 : every (fun i => sAt18 (1560+i)) 520 = true := by decide +kernel
private theorem sAt18From2080 : every (fun i => sAt18 (2080+i)) 245 = true := by decide +kernel
theorem o18 : test 13 12 B13 B12 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 2080 245 (@stitch sAt18 1560 520 (@stitch sAt18 1040 520 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040) sAt18From1560) sAt18From2080)⟩,(@stitch mAt18 640 203 (@stitch mAt18 320 320 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320) mAt18From640)⟩
  decide +kernel
private def mAt19 := maincheck coord 13 12 (spot 20 5) (B13 20) (B12 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 320 = true := by decide +kernel
private theorem mAt19From320 : every (fun i => mAt19 (320+i)) 320 = true := by decide +kernel
private theorem mAt19From640 : every (fun i => mAt19 (640+i)) 320 = true := by decide +kernel
private theorem mAt19From960 : every (fun i => mAt19 (960+i)) 320 = true := by decide +kernel
private theorem mAt19From1280 : every (fun i => mAt19 (1280+i)) 320 = true := by decide +kernel
private theorem mAt19From1600 : every (fun i => mAt19 (1600+i)) 320 = true := by decide +kernel
private theorem mAt19From1920 : every (fun i => mAt19 (1920+i)) 137 = true := by decide +kernel
private def sAt19 := subcheck coord 13 12 (spot 20 5) (B13 20) (B12 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 520 = true := by decide +kernel
private theorem sAt19From520 : every (fun i => sAt19 (520+i)) 520 = true := by decide +kernel
private theorem sAt19From1040 : every (fun i => sAt19 (1040+i)) 336 = true := by decide +kernel
theorem o19 : test 13 12 B13 B12 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 1040 336 (@stitch sAt19 520 520 (@stitch sAt19 0 520 (show every sAt19 0 = true from rfl) sAt19From0) sAt19From520) sAt19From1040)⟩,(@stitch mAt19 1920 137 (@stitch mAt19 1600 320 (@stitch mAt19 1280 320 (@stitch mAt19 960 320 (@stitch mAt19 640 320 (@stitch mAt19 320 320 (@stitch mAt19 0 320 (show every mAt19 0 = true from rfl) mAt19From0) mAt19From320) mAt19From640) mAt19From960) mAt19From1280) mAt19From1600) mAt19From1920)⟩
  decide +kernel
end Interval.Rotor.Weft.V1312
