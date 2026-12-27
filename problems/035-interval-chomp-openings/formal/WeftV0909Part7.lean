import WeftV0909Data
namespace Interval.Rotor.Weft.V0909
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt15 := maincheck coord 9 9 (spot 16 5) (B09 16) (B09 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 320 = true := by decide +kernel
private theorem mAt15From640 : every (fun i => mAt15 (640+i)) 320 = true := by decide +kernel
private theorem mAt15From960 : every (fun i => mAt15 (960+i)) 15 = true := by decide +kernel
private def sAt15 := subcheck coord 9 9 (spot 16 5) (B09 16) (B09 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 520 = true := by decide +kernel
private theorem sAt15From1560 : every (fun i => sAt15 (1560+i)) 520 = true := by decide +kernel
private theorem sAt15From2080 : every (fun i => sAt15 (2080+i)) 520 = true := by decide +kernel
private theorem sAt15From2600 : every (fun i => sAt15 (2600+i)) 520 = true := by decide +kernel
private theorem sAt15From3120 : every (fun i => sAt15 (3120+i)) 520 = true := by decide +kernel
private theorem sAt15From3640 : every (fun i => sAt15 (3640+i)) 172 = true := by decide +kernel
theorem o15 : test 9 9 B09 B09 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 3640 172 (@stitch sAt15 3120 520 (@stitch sAt15 2600 520 (@stitch sAt15 2080 520 (@stitch sAt15 1560 520 (@stitch sAt15 1040 520 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040) sAt15From1560) sAt15From2080) sAt15From2600) sAt15From3120) sAt15From3640)⟩,(@stitch mAt15 960 15 (@stitch mAt15 640 320 (@stitch mAt15 320 320 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320) mAt15From640) mAt15From960)⟩
  decide +kernel
private def mAt16 := maincheck coord 9 9 (spot 17 5) (B09 17) (B09 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 320 = true := by decide +kernel
private theorem mAt16From640 : every (fun i => mAt16 (640+i)) 252 = true := by decide +kernel
private def sAt16 := subcheck coord 9 9 (spot 17 5) (B09 17) (B09 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 520 = true := by decide +kernel
private theorem sAt16From2080 : every (fun i => sAt16 (2080+i)) 520 = true := by decide +kernel
private theorem sAt16From2600 : every (fun i => sAt16 (2600+i)) 199 = true := by decide +kernel
theorem o16 : test 9 9 B09 B09 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 2600 199 (@stitch sAt16 2080 520 (@stitch sAt16 1560 520 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560) sAt16From2080) sAt16From2600)⟩,(@stitch mAt16 640 252 (@stitch mAt16 320 320 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320) mAt16From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0909
