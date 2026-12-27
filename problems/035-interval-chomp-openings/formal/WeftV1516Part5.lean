import WeftV1516Data
namespace Interval.Rotor.Weft.V1516
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt6 := maincheck coord 15 16 (spot 7 5) (B15 7) (B15 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 18 = true := by decide +kernel
private def sAt6 := subcheck coord 15 16 (spot 7 5) (B15 7) (B15 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 520 = true := by decide +kernel
private theorem sAt6From2080 : every (fun i => sAt6 (2080+i)) 520 = true := by decide +kernel
private theorem sAt6From2600 : every (fun i => sAt6 (2600+i)) 520 = true := by decide +kernel
private theorem sAt6From3120 : every (fun i => sAt6 (3120+i)) 520 = true := by decide +kernel
private theorem sAt6From3640 : every (fun i => sAt6 (3640+i)) 520 = true := by decide +kernel
private theorem sAt6From4160 : every (fun i => sAt6 (4160+i)) 167 = true := by decide +kernel
theorem o6 : test 15 16 B15 B15 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 4160 167 (@stitch sAt6 3640 520 (@stitch sAt6 3120 520 (@stitch sAt6 2600 520 (@stitch sAt6 2080 520 (@stitch sAt6 1560 520 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560) sAt6From2080) sAt6From2600) sAt6From3120) sAt6From3640) sAt6From4160)⟩,(@stitch mAt6 640 18 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640)⟩
  decide +kernel
private def mAt7 := maincheck coord 15 16 (spot 8 5) (B15 8) (B15 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 250 = true := by decide +kernel
private def sAt7 := subcheck coord 15 16 (spot 8 5) (B15 8) (B15 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 520 = true := by decide +kernel
private theorem sAt7From1560 : every (fun i => sAt7 (1560+i)) 520 = true := by decide +kernel
private theorem sAt7From2080 : every (fun i => sAt7 (2080+i)) 520 = true := by decide +kernel
private theorem sAt7From2600 : every (fun i => sAt7 (2600+i)) 520 = true := by decide +kernel
private theorem sAt7From3120 : every (fun i => sAt7 (3120+i)) 342 = true := by decide +kernel
theorem o7 : test 15 16 B15 B15 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 3120 342 (@stitch sAt7 2600 520 (@stitch sAt7 2080 520 (@stitch sAt7 1560 520 (@stitch sAt7 1040 520 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040) sAt7From1560) sAt7From2080) sAt7From2600) sAt7From3120)⟩,(@stitch mAt7 320 250 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V1516
