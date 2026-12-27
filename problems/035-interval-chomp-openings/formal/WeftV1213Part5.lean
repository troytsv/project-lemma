import WeftV1213Data
namespace Interval.Rotor.Weft.V1213
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt15 := maincheck coord 12 13 (spot 16 5) (B12 16) (B12 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 175 = true := by decide +kernel
private def sAt15 := subcheck coord 12 13 (spot 16 5) (B12 16) (B12 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 520 = true := by decide +kernel
private theorem sAt15From1560 : every (fun i => sAt15 (1560+i)) 318 = true := by decide +kernel
theorem o15 : test 12 13 B12 B12 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 1560 318 (@stitch sAt15 1040 520 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040) sAt15From1560)⟩,(@stitch mAt15 320 175 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320)⟩
  decide +kernel
private def mAt16 := maincheck coord 12 13 (spot 17 5) (B12 17) (B12 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 151 = true := by decide +kernel
private def sAt16 := subcheck coord 12 13 (spot 17 5) (B12 17) (B12 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 158 = true := by decide +kernel
theorem o16 : test 12 13 B12 B12 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 1560 158 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560)⟩,(@stitch mAt16 320 151 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320)⟩
  decide +kernel
theorem o17 : test 12 13 B12 B12 R J 17 := by
  unfold test entry; decide +kernel
theorem o18 : test 12 13 B12 B12 R J 18 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1213
