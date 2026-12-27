import WeftV1314Data
namespace Interval.Rotor.Weft.V1314
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt5 := maincheck coord 13 14 (spot 6 5) (B13 6) (B13 6) (R 6 5) (R 5 5) (J 6 5)
private theorem mAt5From0 : every (fun i => mAt5 (0+i)) 320 = true := by decide +kernel
private theorem mAt5From320 : every (fun i => mAt5 (320+i)) 65 = true := by decide +kernel
private def sAt5 := subcheck coord 13 14 (spot 6 5) (B13 6) (B13 6) (R 6 5) (R 5 5) (J 6 5)
private theorem sAt5From0 : every (fun i => sAt5 (0+i)) 520 = true := by decide +kernel
private theorem sAt5From520 : every (fun i => sAt5 (520+i)) 520 = true := by decide +kernel
private theorem sAt5From1040 : every (fun i => sAt5 (1040+i)) 520 = true := by decide +kernel
private theorem sAt5From1560 : every (fun i => sAt5 (1560+i)) 520 = true := by decide +kernel
private theorem sAt5From2080 : every (fun i => sAt5 (2080+i)) 520 = true := by decide +kernel
private theorem sAt5From2600 : every (fun i => sAt5 (2600+i)) 26 = true := by decide +kernel
theorem o5 : test 13 14 B13 B13 R J 5 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt5 2600 26 (@stitch sAt5 2080 520 (@stitch sAt5 1560 520 (@stitch sAt5 1040 520 (@stitch sAt5 520 520 (@stitch sAt5 0 520 (show every sAt5 0 = true from rfl) sAt5From0) sAt5From520) sAt5From1040) sAt5From1560) sAt5From2080) sAt5From2600)⟩,(@stitch mAt5 320 65 (@stitch mAt5 0 320 (show every mAt5 0 = true from rfl) mAt5From0) mAt5From320)⟩
  decide +kernel
private def mAt6 := maincheck coord 13 14 (spot 7 5) (B13 7) (B13 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 293 = true := by decide +kernel
private def sAt6 := subcheck coord 13 14 (spot 7 5) (B13 7) (B13 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 520 = true := by decide +kernel
private theorem sAt6From2080 : every (fun i => sAt6 (2080+i)) 520 = true := by decide +kernel
private theorem sAt6From2600 : every (fun i => sAt6 (2600+i)) 362 = true := by decide +kernel
theorem o6 : test 13 14 B13 B13 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 2600 362 (@stitch sAt6 2080 520 (@stitch sAt6 1560 520 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560) sAt6From2080) sAt6From2600)⟩,(@stitch mAt6 320 293 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1314
