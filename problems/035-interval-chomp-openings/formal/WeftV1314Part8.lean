import WeftV1314Data
namespace Interval.Rotor.Weft.V1314
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt17 := maincheck coord 13 14 (spot 18 5) (B13 18) (B13 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 320 = true := by decide +kernel
private theorem mAt17From640 : every (fun i => mAt17 (640+i)) 320 = true := by decide +kernel
private theorem mAt17From960 : every (fun i => mAt17 (960+i)) 131 = true := by decide +kernel
private def sAt17 := subcheck coord 13 14 (spot 18 5) (B13 18) (B13 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 520 = true := by decide +kernel
private theorem sAt17From2080 : every (fun i => sAt17 (2080+i)) 520 = true := by decide +kernel
private theorem sAt17From2600 : every (fun i => sAt17 (2600+i)) 154 = true := by decide +kernel
theorem o17 : test 13 14 B13 B13 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 2600 154 (@stitch sAt17 2080 520 (@stitch sAt17 1560 520 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560) sAt17From2080) sAt17From2600)⟩,(@stitch mAt17 960 131 (@stitch mAt17 640 320 (@stitch mAt17 320 320 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320) mAt17From640) mAt17From960)⟩
  decide +kernel
private def mAt18 := maincheck coord 13 14 (spot 19 5) (B13 19) (B13 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 320 = true := by decide +kernel
private theorem mAt18From640 : every (fun i => mAt18 (640+i)) 320 = true := by decide +kernel
private theorem mAt18From960 : every (fun i => mAt18 (960+i)) 127 = true := by decide +kernel
private def sAt18 := subcheck coord 13 14 (spot 19 5) (B13 19) (B13 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 520 = true := by decide +kernel
private theorem sAt18From1560 : every (fun i => sAt18 (1560+i)) 520 = true := by decide +kernel
private theorem sAt18From2080 : every (fun i => sAt18 (2080+i)) 520 = true := by decide +kernel
private theorem sAt18From2600 : every (fun i => sAt18 (2600+i)) 68 = true := by decide +kernel
theorem o18 : test 13 14 B13 B13 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 2600 68 (@stitch sAt18 2080 520 (@stitch sAt18 1560 520 (@stitch sAt18 1040 520 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040) sAt18From1560) sAt18From2080) sAt18From2600)⟩,(@stitch mAt18 960 127 (@stitch mAt18 640 320 (@stitch mAt18 320 320 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320) mAt18From640) mAt18From960)⟩
  decide +kernel
end Interval.Rotor.Weft.V1314
