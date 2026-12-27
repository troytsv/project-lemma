import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt31 := maincheck coord 2 2 (spot 32 5) (B02 32) (B02 32) (R 32 5) (R 31 5) (J 32 5)
private theorem mAt31From0 : every (fun i => mAt31 (0+i)) 320 = true := by decide +kernel
private theorem mAt31From320 : every (fun i => mAt31 (320+i)) 224 = true := by decide +kernel
private def sAt31 := subcheck coord 2 2 (spot 32 5) (B02 32) (B02 32) (R 32 5) (R 31 5) (J 32 5)
private theorem sAt31From0 : every (fun i => sAt31 (0+i)) 520 = true := by decide +kernel
private theorem sAt31From520 : every (fun i => sAt31 (520+i)) 520 = true := by decide +kernel
private theorem sAt31From1040 : every (fun i => sAt31 (1040+i)) 167 = true := by decide +kernel
theorem o31 : test 2 2 B02 B02 R J 31 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt31 1040 167 (@stitch sAt31 520 520 (@stitch sAt31 0 520 (show every sAt31 0 = true from rfl) sAt31From0) sAt31From520) sAt31From1040)⟩,(@stitch mAt31 320 224 (@stitch mAt31 0 320 (show every mAt31 0 = true from rfl) mAt31From0) mAt31From320)⟩
  decide +kernel
private def mAt32 := maincheck coord 2 2 (spot 33 5) (B02 33) (B02 33) (R 33 5) (R 32 5) (J 33 5)
private theorem mAt32From0 : every (fun i => mAt32 (0+i)) 320 = true := by decide +kernel
private theorem mAt32From320 : every (fun i => mAt32 (320+i)) 237 = true := by decide +kernel
private def sAt32 := subcheck coord 2 2 (spot 33 5) (B02 33) (B02 33) (R 33 5) (R 32 5) (J 33 5)
private theorem sAt32From0 : every (fun i => sAt32 (0+i)) 520 = true := by decide +kernel
private theorem sAt32From520 : every (fun i => sAt32 (520+i)) 520 = true := by decide +kernel
private theorem sAt32From1040 : every (fun i => sAt32 (1040+i)) 234 = true := by decide +kernel
theorem o32 : test 2 2 B02 B02 R J 32 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt32 1040 234 (@stitch sAt32 520 520 (@stitch sAt32 0 520 (show every sAt32 0 = true from rfl) sAt32From0) sAt32From520) sAt32From1040)⟩,(@stitch mAt32 320 237 (@stitch mAt32 0 320 (show every mAt32 0 = true from rfl) mAt32From0) mAt32From320)⟩
  decide +kernel
private def mAt33 := maincheck coord 2 2 (spot 34 5) (B02 34) (B02 34) (R 34 5) (R 33 5) (J 34 5)
private theorem mAt33From0 : every (fun i => mAt33 (0+i)) 320 = true := by decide +kernel
private theorem mAt33From320 : every (fun i => mAt33 (320+i)) 224 = true := by decide +kernel
private def sAt33 := subcheck coord 2 2 (spot 34 5) (B02 34) (B02 34) (R 34 5) (R 33 5) (J 34 5)
private theorem sAt33From0 : every (fun i => sAt33 (0+i)) 520 = true := by decide +kernel
private theorem sAt33From520 : every (fun i => sAt33 (520+i)) 520 = true := by decide +kernel
private theorem sAt33From1040 : every (fun i => sAt33 (1040+i)) 167 = true := by decide +kernel
theorem o33 : test 2 2 B02 B02 R J 33 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt33 1040 167 (@stitch sAt33 520 520 (@stitch sAt33 0 520 (show every sAt33 0 = true from rfl) sAt33From0) sAt33From520) sAt33From1040)⟩,(@stitch mAt33 320 224 (@stitch mAt33 0 320 (show every mAt33 0 = true from rfl) mAt33From0) mAt33From320)⟩
  decide +kernel
private def mAt34 := maincheck coord 2 2 (spot 35 5) (B02 35) (B02 35) (R 35 5) (R 34 5) (J 35 5)
private theorem mAt34From0 : every (fun i => mAt34 (0+i)) 320 = true := by decide +kernel
private theorem mAt34From320 : every (fun i => mAt34 (320+i)) 237 = true := by decide +kernel
private def sAt34 := subcheck coord 2 2 (spot 35 5) (B02 35) (B02 35) (R 35 5) (R 34 5) (J 35 5)
private theorem sAt34From0 : every (fun i => sAt34 (0+i)) 520 = true := by decide +kernel
private theorem sAt34From520 : every (fun i => sAt34 (520+i)) 520 = true := by decide +kernel
private theorem sAt34From1040 : every (fun i => sAt34 (1040+i)) 234 = true := by decide +kernel
theorem o34 : test 2 2 B02 B02 R J 34 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt34 1040 234 (@stitch sAt34 520 520 (@stitch sAt34 0 520 (show every sAt34 0 = true from rfl) sAt34From0) sAt34From520) sAt34From1040)⟩,(@stitch mAt34 320 237 (@stitch mAt34 0 320 (show every mAt34 0 = true from rfl) mAt34From0) mAt34From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0202
