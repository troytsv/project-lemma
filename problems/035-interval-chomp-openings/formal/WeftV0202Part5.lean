import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt23 := maincheck coord 2 2 (spot 24 5) (B02 24) (B02 24) (R 24 5) (R 23 5) (J 24 5)
private theorem mAt23From0 : every (fun i => mAt23 (0+i)) 320 = true := by decide +kernel
private theorem mAt23From320 : every (fun i => mAt23 (320+i)) 224 = true := by decide +kernel
private def sAt23 := subcheck coord 2 2 (spot 24 5) (B02 24) (B02 24) (R 24 5) (R 23 5) (J 24 5)
private theorem sAt23From0 : every (fun i => sAt23 (0+i)) 520 = true := by decide +kernel
private theorem sAt23From520 : every (fun i => sAt23 (520+i)) 520 = true := by decide +kernel
private theorem sAt23From1040 : every (fun i => sAt23 (1040+i)) 167 = true := by decide +kernel
theorem o23 : test 2 2 B02 B02 R J 23 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt23 1040 167 (@stitch sAt23 520 520 (@stitch sAt23 0 520 (show every sAt23 0 = true from rfl) sAt23From0) sAt23From520) sAt23From1040)⟩,(@stitch mAt23 320 224 (@stitch mAt23 0 320 (show every mAt23 0 = true from rfl) mAt23From0) mAt23From320)⟩
  decide +kernel
private def mAt24 := maincheck coord 2 2 (spot 25 5) (B02 25) (B02 25) (R 25 5) (R 24 5) (J 25 5)
private theorem mAt24From0 : every (fun i => mAt24 (0+i)) 320 = true := by decide +kernel
private theorem mAt24From320 : every (fun i => mAt24 (320+i)) 237 = true := by decide +kernel
private def sAt24 := subcheck coord 2 2 (spot 25 5) (B02 25) (B02 25) (R 25 5) (R 24 5) (J 25 5)
private theorem sAt24From0 : every (fun i => sAt24 (0+i)) 520 = true := by decide +kernel
private theorem sAt24From520 : every (fun i => sAt24 (520+i)) 520 = true := by decide +kernel
private theorem sAt24From1040 : every (fun i => sAt24 (1040+i)) 234 = true := by decide +kernel
theorem o24 : test 2 2 B02 B02 R J 24 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt24 1040 234 (@stitch sAt24 520 520 (@stitch sAt24 0 520 (show every sAt24 0 = true from rfl) sAt24From0) sAt24From520) sAt24From1040)⟩,(@stitch mAt24 320 237 (@stitch mAt24 0 320 (show every mAt24 0 = true from rfl) mAt24From0) mAt24From320)⟩
  decide +kernel
private def mAt25 := maincheck coord 2 2 (spot 26 5) (B02 26) (B02 26) (R 26 5) (R 25 5) (J 26 5)
private theorem mAt25From0 : every (fun i => mAt25 (0+i)) 320 = true := by decide +kernel
private theorem mAt25From320 : every (fun i => mAt25 (320+i)) 224 = true := by decide +kernel
private def sAt25 := subcheck coord 2 2 (spot 26 5) (B02 26) (B02 26) (R 26 5) (R 25 5) (J 26 5)
private theorem sAt25From0 : every (fun i => sAt25 (0+i)) 520 = true := by decide +kernel
private theorem sAt25From520 : every (fun i => sAt25 (520+i)) 520 = true := by decide +kernel
private theorem sAt25From1040 : every (fun i => sAt25 (1040+i)) 167 = true := by decide +kernel
theorem o25 : test 2 2 B02 B02 R J 25 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt25 1040 167 (@stitch sAt25 520 520 (@stitch sAt25 0 520 (show every sAt25 0 = true from rfl) sAt25From0) sAt25From520) sAt25From1040)⟩,(@stitch mAt25 320 224 (@stitch mAt25 0 320 (show every mAt25 0 = true from rfl) mAt25From0) mAt25From320)⟩
  decide +kernel
private def mAt26 := maincheck coord 2 2 (spot 27 5) (B02 27) (B02 27) (R 27 5) (R 26 5) (J 27 5)
private theorem mAt26From0 : every (fun i => mAt26 (0+i)) 320 = true := by decide +kernel
private theorem mAt26From320 : every (fun i => mAt26 (320+i)) 237 = true := by decide +kernel
private def sAt26 := subcheck coord 2 2 (spot 27 5) (B02 27) (B02 27) (R 27 5) (R 26 5) (J 27 5)
private theorem sAt26From0 : every (fun i => sAt26 (0+i)) 520 = true := by decide +kernel
private theorem sAt26From520 : every (fun i => sAt26 (520+i)) 520 = true := by decide +kernel
private theorem sAt26From1040 : every (fun i => sAt26 (1040+i)) 234 = true := by decide +kernel
theorem o26 : test 2 2 B02 B02 R J 26 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt26 1040 234 (@stitch sAt26 520 520 (@stitch sAt26 0 520 (show every sAt26 0 = true from rfl) sAt26From0) sAt26From520) sAt26From1040)⟩,(@stitch mAt26 320 237 (@stitch mAt26 0 320 (show every mAt26 0 = true from rfl) mAt26From0) mAt26From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0202
