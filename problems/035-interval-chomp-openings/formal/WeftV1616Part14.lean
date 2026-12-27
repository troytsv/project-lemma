import WeftV1616Data
namespace Interval.Rotor.Weft.V1616
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt24 := maincheck coord 16 16 (spot 25 5) (B16 25) (B16 25) (R 25 5) (R 24 5) (J 25 5)
private theorem mAt24From0 : every (fun i => mAt24 (0+i)) 320 = true := by decide +kernel
private theorem mAt24From320 : every (fun i => mAt24 (320+i)) 256 = true := by decide +kernel
private def sAt24 := subcheck coord 16 16 (spot 25 5) (B16 25) (B16 25) (R 25 5) (R 24 5) (J 25 5)
private theorem sAt24From0 : every (fun i => sAt24 (0+i)) 520 = true := by decide +kernel
private theorem sAt24From520 : every (fun i => sAt24 (520+i)) 520 = true := by decide +kernel
private theorem sAt24From1040 : every (fun i => sAt24 (1040+i)) 132 = true := by decide +kernel
theorem o24 : test 16 16 B16 B16 R J 24 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt24 1040 132 (@stitch sAt24 520 520 (@stitch sAt24 0 520 (show every sAt24 0 = true from rfl) sAt24From0) sAt24From520) sAt24From1040)⟩,(@stitch mAt24 320 256 (@stitch mAt24 0 320 (show every mAt24 0 = true from rfl) mAt24From0) mAt24From320)⟩
  decide +kernel
theorem o25 : test 16 16 B16 B16 R J 25 := by
  unfold test entry; decide +kernel
theorem o26 : test 16 16 B16 B16 R J 26 := by
  unfold test entry; decide +kernel
theorem o27 : test 16 16 B16 B16 R J 27 := by
  unfold test entry; decide +kernel
theorem o28 : test 16 16 B16 B16 R J 28 := by
  unfold test entry; decide +kernel
theorem o29 : test 16 16 B16 B16 R J 29 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1616
