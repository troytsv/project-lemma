import WeftV0910Data
namespace Interval.Rotor.Weft.V0910
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt14 := maincheck coord 9 10 (spot 15 5) (B09 15) (B09 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 165 = true := by decide +kernel
private def sAt14 := subcheck coord 9 10 (spot 15 5) (B09 15) (B09 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 520 = true := by decide +kernel
private theorem sAt14From1040 : every (fun i => sAt14 (1040+i)) 520 = true := by decide +kernel
private theorem sAt14From1560 : every (fun i => sAt14 (1560+i)) 439 = true := by decide +kernel
theorem o14 : test 9 10 B09 B09 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 1560 439 (@stitch sAt14 1040 520 (@stitch sAt14 520 520 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520) sAt14From1040) sAt14From1560)⟩,(@stitch mAt14 320 165 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320)⟩
  decide +kernel
private def mAt15 := maincheck coord 9 10 (spot 16 5) (B09 16) (B09 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 259 = true := by decide +kernel
private def sAt15 := subcheck coord 9 10 (spot 16 5) (B09 16) (B09 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 520 = true := by decide +kernel
private theorem sAt15From1560 : every (fun i => sAt15 (1560+i)) 520 = true := by decide +kernel
private theorem sAt15From2080 : every (fun i => sAt15 (2080+i)) 520 = true := by decide +kernel
private theorem sAt15From2600 : every (fun i => sAt15 (2600+i)) 101 = true := by decide +kernel
theorem o15 : test 9 10 B09 B09 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 2600 101 (@stitch sAt15 2080 520 (@stitch sAt15 1560 520 (@stitch sAt15 1040 520 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040) sAt15From1560) sAt15From2080) sAt15From2600)⟩,(@stitch mAt15 320 259 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320)⟩
  decide +kernel
private def mAt16 := maincheck coord 9 10 (spot 17 5) (B09 17) (B09 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 188 = true := by decide +kernel
private def sAt16 := subcheck coord 9 10 (spot 17 5) (B09 17) (B09 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 520 = true := by decide +kernel
private theorem sAt16From2080 : every (fun i => sAt16 (2080+i)) 426 = true := by decide +kernel
theorem o16 : test 9 10 B09 B09 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 2080 426 (@stitch sAt16 1560 520 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560) sAt16From2080)⟩,(@stitch mAt16 320 188 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0910
