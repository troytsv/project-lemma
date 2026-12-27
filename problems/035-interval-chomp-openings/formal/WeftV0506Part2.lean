import WeftV0506Data
namespace Interval.Rotor.Weft.V0506
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt9 := maincheck coord 5 6 (spot 10 5) (B05 10) (B05 10) (R 10 5) (R 9 5) (J 10 5)
private theorem mAt9From0 : every (fun i => mAt9 (0+i)) 320 = true := by decide +kernel
private theorem mAt9From320 : every (fun i => mAt9 (320+i)) 142 = true := by decide +kernel
private def sAt9 := subcheck coord 5 6 (spot 10 5) (B05 10) (B05 10) (R 10 5) (R 9 5) (J 10 5)
private theorem sAt9From0 : every (fun i => sAt9 (0+i)) 520 = true := by decide +kernel
private theorem sAt9From520 : every (fun i => sAt9 (520+i)) 520 = true := by decide +kernel
private theorem sAt9From1040 : every (fun i => sAt9 (1040+i)) 520 = true := by decide +kernel
private theorem sAt9From1560 : every (fun i => sAt9 (1560+i)) 520 = true := by decide +kernel
private theorem sAt9From2080 : every (fun i => sAt9 (2080+i)) 520 = true := by decide +kernel
private theorem sAt9From2600 : every (fun i => sAt9 (2600+i)) 520 = true := by decide +kernel
private theorem sAt9From3120 : every (fun i => sAt9 (3120+i)) 139 = true := by decide +kernel
theorem o9 : test 5 6 B05 B05 R J 9 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt9 3120 139 (@stitch sAt9 2600 520 (@stitch sAt9 2080 520 (@stitch sAt9 1560 520 (@stitch sAt9 1040 520 (@stitch sAt9 520 520 (@stitch sAt9 0 520 (show every sAt9 0 = true from rfl) sAt9From0) sAt9From520) sAt9From1040) sAt9From1560) sAt9From2080) sAt9From2600) sAt9From3120)⟩,(@stitch mAt9 320 142 (@stitch mAt9 0 320 (show every mAt9 0 = true from rfl) mAt9From0) mAt9From320)⟩
  decide +kernel
private def mAt10 := maincheck coord 5 6 (spot 11 5) (B05 11) (B05 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 214 = true := by decide +kernel
private def sAt10 := subcheck coord 5 6 (spot 11 5) (B05 11) (B05 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 520 = true := by decide +kernel
private theorem sAt10From1040 : every (fun i => sAt10 (1040+i)) 520 = true := by decide +kernel
private theorem sAt10From1560 : every (fun i => sAt10 (1560+i)) 520 = true := by decide +kernel
private theorem sAt10From2080 : every (fun i => sAt10 (2080+i)) 520 = true := by decide +kernel
private theorem sAt10From2600 : every (fun i => sAt10 (2600+i)) 520 = true := by decide +kernel
private theorem sAt10From3120 : every (fun i => sAt10 (3120+i)) 520 = true := by decide +kernel
private theorem sAt10From3640 : every (fun i => sAt10 (3640+i)) 520 = true := by decide +kernel
private theorem sAt10From4160 : every (fun i => sAt10 (4160+i)) 375 = true := by decide +kernel
theorem o10 : test 5 6 B05 B05 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 4160 375 (@stitch sAt10 3640 520 (@stitch sAt10 3120 520 (@stitch sAt10 2600 520 (@stitch sAt10 2080 520 (@stitch sAt10 1560 520 (@stitch sAt10 1040 520 (@stitch sAt10 520 520 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520) sAt10From1040) sAt10From1560) sAt10From2080) sAt10From2600) sAt10From3120) sAt10From3640) sAt10From4160)⟩,(@stitch mAt10 320 214 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0506
