import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt35 := maincheck coord 2 2 (spot 36 5) (B02 36) (B02 36) (R 36 5) (R 35 5) (J 36 5)
private theorem mAt35From0 : every (fun i => mAt35 (0+i)) 320 = true := by decide +kernel
private theorem mAt35From320 : every (fun i => mAt35 (320+i)) 224 = true := by decide +kernel
private def sAt35 := subcheck coord 2 2 (spot 36 5) (B02 36) (B02 36) (R 36 5) (R 35 5) (J 36 5)
private theorem sAt35From0 : every (fun i => sAt35 (0+i)) 520 = true := by decide +kernel
private theorem sAt35From520 : every (fun i => sAt35 (520+i)) 520 = true := by decide +kernel
private theorem sAt35From1040 : every (fun i => sAt35 (1040+i)) 167 = true := by decide +kernel
theorem o35 : test 2 2 B02 B02 R J 35 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt35 1040 167 (@stitch sAt35 520 520 (@stitch sAt35 0 520 (show every sAt35 0 = true from rfl) sAt35From0) sAt35From520) sAt35From1040)⟩,(@stitch mAt35 320 224 (@stitch mAt35 0 320 (show every mAt35 0 = true from rfl) mAt35From0) mAt35From320)⟩
  decide +kernel
private def mAt36 := maincheck coord 2 2 (spot 37 5) (B02 37) (B02 37) (R 37 5) (R 36 5) (J 37 5)
private theorem mAt36From0 : every (fun i => mAt36 (0+i)) 320 = true := by decide +kernel
private theorem mAt36From320 : every (fun i => mAt36 (320+i)) 237 = true := by decide +kernel
private def sAt36 := subcheck coord 2 2 (spot 37 5) (B02 37) (B02 37) (R 37 5) (R 36 5) (J 37 5)
private theorem sAt36From0 : every (fun i => sAt36 (0+i)) 520 = true := by decide +kernel
private theorem sAt36From520 : every (fun i => sAt36 (520+i)) 520 = true := by decide +kernel
private theorem sAt36From1040 : every (fun i => sAt36 (1040+i)) 231 = true := by decide +kernel
theorem o36 : test 2 2 B02 B02 R J 36 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt36 1040 231 (@stitch sAt36 520 520 (@stitch sAt36 0 520 (show every sAt36 0 = true from rfl) sAt36From0) sAt36From520) sAt36From1040)⟩,(@stitch mAt36 320 237 (@stitch mAt36 0 320 (show every mAt36 0 = true from rfl) mAt36From0) mAt36From320)⟩
  decide +kernel
private def mAt37 := maincheck coord 2 2 (spot 38 5) (B02 38) (B02 38) (R 38 5) (R 37 5) (J 38 5)
private theorem mAt37From0 : every (fun i => mAt37 (0+i)) 320 = true := by decide +kernel
private theorem mAt37From320 : every (fun i => mAt37 (320+i)) 224 = true := by decide +kernel
private def sAt37 := subcheck coord 2 2 (spot 38 5) (B02 38) (B02 38) (R 38 5) (R 37 5) (J 38 5)
private theorem sAt37From0 : every (fun i => sAt37 (0+i)) 520 = true := by decide +kernel
private theorem sAt37From520 : every (fun i => sAt37 (520+i)) 520 = true := by decide +kernel
private theorem sAt37From1040 : every (fun i => sAt37 (1040+i)) 147 = true := by decide +kernel
theorem o37 : test 2 2 B02 B02 R J 37 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt37 1040 147 (@stitch sAt37 520 520 (@stitch sAt37 0 520 (show every sAt37 0 = true from rfl) sAt37From0) sAt37From520) sAt37From1040)⟩,(@stitch mAt37 320 224 (@stitch mAt37 0 320 (show every mAt37 0 = true from rfl) mAt37From0) mAt37From320)⟩
  decide +kernel
private def mAt38 := maincheck coord 2 2 (spot 39 5) (B02 39) (B02 39) (R 39 5) (R 38 5) (J 39 5)
private theorem mAt38From0 : every (fun i => mAt38 (0+i)) 320 = true := by decide +kernel
private theorem mAt38From320 : every (fun i => mAt38 (320+i)) 237 = true := by decide +kernel
private def sAt38 := subcheck coord 2 2 (spot 39 5) (B02 39) (B02 39) (R 39 5) (R 38 5) (J 39 5)
private theorem sAt38From0 : every (fun i => sAt38 (0+i)) 520 = true := by decide +kernel
private theorem sAt38From520 : every (fun i => sAt38 (520+i)) 520 = true := by decide +kernel
private theorem sAt38From1040 : every (fun i => sAt38 (1040+i)) 139 = true := by decide +kernel
theorem o38 : test 2 2 B02 B02 R J 38 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt38 1040 139 (@stitch sAt38 520 520 (@stitch sAt38 0 520 (show every sAt38 0 = true from rfl) sAt38From0) sAt38From520) sAt38From1040)⟩,(@stitch mAt38 320 237 (@stitch mAt38 0 320 (show every mAt38 0 = true from rfl) mAt38From0) mAt38From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0202
