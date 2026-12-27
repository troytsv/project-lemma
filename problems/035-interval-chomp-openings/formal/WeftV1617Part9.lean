import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt16 := maincheck coord 16 17 (spot 17 5) (B16 17) (B16 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 267 = true := by decide +kernel
private def sAt16 := subcheck coord 16 17 (spot 17 5) (B16 17) (B16 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 520 = true := by decide +kernel
private theorem sAt16From2080 : every (fun i => sAt16 (2080+i)) 520 = true := by decide +kernel
private theorem sAt16From2600 : every (fun i => sAt16 (2600+i)) 349 = true := by decide +kernel
theorem o16 : test 16 17 B16 B16 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 2600 349 (@stitch sAt16 2080 520 (@stitch sAt16 1560 520 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560) sAt16From2080) sAt16From2600)⟩,(@stitch mAt16 320 267 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320)⟩
  decide +kernel
private def mAt17 := maincheck coord 16 17 (spot 18 5) (B16 18) (B16 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 259 = true := by decide +kernel
private def sAt17 := subcheck coord 16 17 (spot 18 5) (B16 18) (B16 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 520 = true := by decide +kernel
private theorem sAt17From1560 : every (fun i => sAt17 (1560+i)) 520 = true := by decide +kernel
private theorem sAt17From2080 : every (fun i => sAt17 (2080+i)) 520 = true := by decide +kernel
private theorem sAt17From2600 : every (fun i => sAt17 (2600+i)) 301 = true := by decide +kernel
theorem o17 : test 16 17 B16 B16 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 2600 301 (@stitch sAt17 2080 520 (@stitch sAt17 1560 520 (@stitch sAt17 1040 520 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040) sAt17From1560) sAt17From2080) sAt17From2600)⟩,(@stitch mAt17 320 259 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
