import WeftV1415Data
namespace Interval.Rotor.Weft.V1415
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt17 := maincheck coord 14 15 (spot 18 5) (B14 18) (B14 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 284 = true := by decide +kernel
private def sAt17 := subcheck coord 14 15 (spot 18 5) (B14 18) (B14 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 520 = true := by decide +kernel
private theorem sAt17From2080 : every (fun i => sAt17 (2080+i)) 150 = true := by decide +kernel
theorem o17 : test 14 15 B14 B14 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 2080 150 (@stitch sAt17 1560 520 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560) sAt17From2080)⟩,(@stitch mAt17 0 284 (show every mAt17 0 = true from rfl) mAt17From0)⟩
  decide +kernel
private def mAt18 := maincheck coord 14 15 (spot 19 5) (B14 19) (B14 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 283 = true := by decide +kernel
private def sAt18 := subcheck coord 14 15 (spot 19 5) (B14 19) (B14 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 520 = true := by decide +kernel
private theorem sAt18From1560 : every (fun i => sAt18 (1560+i)) 520 = true := by decide +kernel
private theorem sAt18From2080 : every (fun i => sAt18 (2080+i)) 43 = true := by decide +kernel
theorem o18 : test 14 15 B14 B14 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 2080 43 (@stitch sAt18 1560 520 (@stitch sAt18 1040 520 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040) sAt18From1560) sAt18From2080)⟩,(@stitch mAt18 0 283 (show every mAt18 0 = true from rfl) mAt18From0)⟩
  decide +kernel
private def mAt19 := maincheck coord 14 15 (spot 20 5) (B14 20) (B14 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 270 = true := by decide +kernel
private def sAt19 := subcheck coord 14 15 (spot 20 5) (B14 20) (B14 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 520 = true := by decide +kernel
private theorem sAt19From520 : every (fun i => sAt19 (520+i)) 520 = true := by decide +kernel
private theorem sAt19From1040 : every (fun i => sAt19 (1040+i)) 520 = true := by decide +kernel
private theorem sAt19From1560 : every (fun i => sAt19 (1560+i)) 501 = true := by decide +kernel
theorem o19 : test 14 15 B14 B14 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 1560 501 (@stitch sAt19 1040 520 (@stitch sAt19 520 520 (@stitch sAt19 0 520 (show every sAt19 0 = true from rfl) sAt19From0) sAt19From520) sAt19From1040) sAt19From1560)⟩,(@stitch mAt19 0 270 (show every mAt19 0 = true from rfl) mAt19From0)⟩
  decide +kernel
end Interval.Rotor.Weft.V1415
