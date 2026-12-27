import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt16 := maincheck coord 15 16 (spot 17 5) (B15 17) (B15 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 95 = true := by decide +kernel
private def sAt16 := subcheck coord 15 16 (spot 17 5) (B15 17) (B15 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 520 = true := by decide +kernel
private theorem sAt16From2080 : every (fun i => sAt16 (2080+i)) 36 = true := by decide +kernel
theorem o16 : test 15 16 B15 B15 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 2080 36 (@stitch sAt16 1560 520 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560) sAt16From2080)⟩,(@stitch mAt16 320 95 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320)⟩
  decide +kernel
private def mAt17 := maincheck coord 15 16 (spot 18 5) (B15 18) (B15 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 86 = true := by decide +kernel
private def sAt17 := subcheck coord 15 16 (spot 18 5) (B15 18) (B15 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 504 = true := by decide +kernel
theorem o17 : test 15 16 B15 B15 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 1560 504 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560)⟩,(@stitch mAt17 320 86 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320)⟩
  decide +kernel
private def mAt18 := maincheck coord 15 16 (spot 19 5) (B15 19) (B15 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 86 = true := by decide +kernel
private def sAt18 := subcheck coord 15 16 (spot 19 5) (B15 19) (B15 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 520 = true := by decide +kernel
private theorem sAt18From1560 : every (fun i => sAt18 (1560+i)) 474 = true := by decide +kernel
theorem o18 : test 15 16 B15 B15 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 1560 474 (@stitch sAt18 1040 520 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040) sAt18From1560)⟩,(@stitch mAt18 320 86 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
