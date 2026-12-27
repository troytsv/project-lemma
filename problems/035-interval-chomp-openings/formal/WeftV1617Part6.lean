import WeftV1617Data
namespace Interval.Rotor.Weft.V1617
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt10 := maincheck coord 16 17 (spot 11 5) (B16 11) (B16 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 290 = true := by decide +kernel
private def sAt10 := subcheck coord 16 17 (spot 11 5) (B16 11) (B16 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 520 = true := by decide +kernel
private theorem sAt10From2080 : every (fun i => sAt10 (2080+i)) 520 = true := by decide +kernel
private theorem sAt10From2600 : every (fun i => sAt10 (2600+i)) 520 = true := by decide +kernel
private theorem sAt10From3120 : every (fun i => sAt10 (3120+i)) 81 = true := by decide +kernel
theorem o10 : test 16 17 B16 B16 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 3120 81 (@stitch sAt10 2600 520 (@stitch sAt10 2080 520 (@stitch sAt10 1560 520 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560) sAt10From2080) sAt10From2600) sAt10From3120)⟩,(@stitch mAt10 320 290 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320)⟩
  decide +kernel
private def mAt11 := maincheck coord 16 17 (spot 12 5) (B16 12) (B16 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 274 = true := by decide +kernel
private def sAt11 := subcheck coord 16 17 (spot 12 5) (B16 12) (B16 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 520 = true := by decide +kernel
private theorem sAt11From1040 : every (fun i => sAt11 (1040+i)) 520 = true := by decide +kernel
private theorem sAt11From1560 : every (fun i => sAt11 (1560+i)) 520 = true := by decide +kernel
private theorem sAt11From2080 : every (fun i => sAt11 (2080+i)) 520 = true := by decide +kernel
private theorem sAt11From2600 : every (fun i => sAt11 (2600+i)) 443 = true := by decide +kernel
theorem o11 : test 16 17 B16 B16 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 2600 443 (@stitch sAt11 2080 520 (@stitch sAt11 1560 520 (@stitch sAt11 1040 520 (@stitch sAt11 520 520 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520) sAt11From1040) sAt11From1560) sAt11From2080) sAt11From2600)⟩,(@stitch mAt11 320 274 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1617
