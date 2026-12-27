import WeftV0809Data
namespace Interval.Rotor.Weft.V0809
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt10 := maincheck coord 8 9 (spot 11 5) (B08 11) (B08 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 294 = true := by decide +kernel
private def sAt10 := subcheck coord 8 9 (spot 11 5) (B08 11) (B08 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 362 = true := by decide +kernel
theorem o10 : test 8 9 B08 B08 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 1560 362 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560)⟩,(@stitch mAt10 0 294 (show every mAt10 0 = true from rfl) mAt10From0)⟩
  decide +kernel
theorem o11 : test 8 9 B08 B08 R J 11 := by
  unfold test entry; decide +kernel
private def mAt12 := maincheck coord 8 9 (spot 13 5) (B08 13) (B08 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 51 = true := by decide +kernel
private def sAt12 := subcheck coord 8 9 (spot 13 5) (B08 13) (B08 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 520 = true := by decide +kernel
private theorem sAt12From1560 : every (fun i => sAt12 (1560+i)) 520 = true := by decide +kernel
private theorem sAt12From2080 : every (fun i => sAt12 (2080+i)) 520 = true := by decide +kernel
private theorem sAt12From2600 : every (fun i => sAt12 (2600+i)) 520 = true := by decide +kernel
private theorem sAt12From3120 : every (fun i => sAt12 (3120+i)) 520 = true := by decide +kernel
private theorem sAt12From3640 : every (fun i => sAt12 (3640+i)) 132 = true := by decide +kernel
theorem o12 : test 8 9 B08 B08 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 3640 132 (@stitch sAt12 3120 520 (@stitch sAt12 2600 520 (@stitch sAt12 2080 520 (@stitch sAt12 1560 520 (@stitch sAt12 1040 520 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040) sAt12From1560) sAt12From2080) sAt12From2600) sAt12From3120) sAt12From3640)⟩,(@stitch mAt12 320 51 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0809
