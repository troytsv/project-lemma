import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt30 := maincheck coord 2 1 (spot 31 5) (B02 31) (B01 31) (R 31 5) (R 30 5) (J 31 5)
private theorem mAt30From0 : every (fun i => mAt30 (0+i)) 320 = true := by decide +kernel
private theorem mAt30From320 : every (fun i => mAt30 (320+i)) 320 = true := by decide +kernel
private theorem mAt30From640 : every (fun i => mAt30 (640+i)) 320 = true := by decide +kernel
private theorem mAt30From960 : every (fun i => mAt30 (960+i)) 18 = true := by decide +kernel
private def sAt30 := subcheck coord 2 1 (spot 31 5) (B02 31) (B01 31) (R 31 5) (R 30 5) (J 31 5)
private theorem sAt30From0 : every (fun i => sAt30 (0+i)) 496 = true := by decide +kernel
theorem o30 : test 2 1 B02 B01 R J 30 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt30 0 496 (show every sAt30 0 = true from rfl) sAt30From0)⟩,(@stitch mAt30 960 18 (@stitch mAt30 640 320 (@stitch mAt30 320 320 (@stitch mAt30 0 320 (show every mAt30 0 = true from rfl) mAt30From0) mAt30From320) mAt30From640) mAt30From960)⟩
  decide +kernel
private def mAt31 := maincheck coord 2 1 (spot 32 5) (B02 32) (B01 32) (R 32 5) (R 31 5) (J 32 5)
private theorem mAt31From0 : every (fun i => mAt31 (0+i)) 320 = true := by decide +kernel
private theorem mAt31From320 : every (fun i => mAt31 (320+i)) 320 = true := by decide +kernel
private theorem mAt31From640 : every (fun i => mAt31 (640+i)) 254 = true := by decide +kernel
private def sAt31 := subcheck coord 2 1 (spot 32 5) (B02 32) (B01 32) (R 32 5) (R 31 5) (J 32 5)
private theorem sAt31From0 : every (fun i => sAt31 (0+i)) 445 = true := by decide +kernel
theorem o31 : test 2 1 B02 B01 R J 31 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt31 0 445 (show every sAt31 0 = true from rfl) sAt31From0)⟩,(@stitch mAt31 640 254 (@stitch mAt31 320 320 (@stitch mAt31 0 320 (show every mAt31 0 = true from rfl) mAt31From0) mAt31From320) mAt31From640)⟩
  decide +kernel
private def mAt32 := maincheck coord 2 1 (spot 33 5) (B02 33) (B01 33) (R 33 5) (R 32 5) (J 33 5)
private theorem mAt32From0 : every (fun i => mAt32 (0+i)) 320 = true := by decide +kernel
private theorem mAt32From320 : every (fun i => mAt32 (320+i)) 320 = true := by decide +kernel
private theorem mAt32From640 : every (fun i => mAt32 (640+i)) 320 = true := by decide +kernel
private theorem mAt32From960 : every (fun i => mAt32 (960+i)) 18 = true := by decide +kernel
private def sAt32 := subcheck coord 2 1 (spot 33 5) (B02 33) (B01 33) (R 33 5) (R 32 5) (J 33 5)
private theorem sAt32From0 : every (fun i => sAt32 (0+i)) 496 = true := by decide +kernel
theorem o32 : test 2 1 B02 B01 R J 32 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt32 0 496 (show every sAt32 0 = true from rfl) sAt32From0)⟩,(@stitch mAt32 960 18 (@stitch mAt32 640 320 (@stitch mAt32 320 320 (@stitch mAt32 0 320 (show every mAt32 0 = true from rfl) mAt32From0) mAt32From320) mAt32From640) mAt32From960)⟩
  decide +kernel
private def mAt33 := maincheck coord 2 1 (spot 34 5) (B02 34) (B01 34) (R 34 5) (R 33 5) (J 34 5)
private theorem mAt33From0 : every (fun i => mAt33 (0+i)) 320 = true := by decide +kernel
private theorem mAt33From320 : every (fun i => mAt33 (320+i)) 320 = true := by decide +kernel
private theorem mAt33From640 : every (fun i => mAt33 (640+i)) 254 = true := by decide +kernel
private def sAt33 := subcheck coord 2 1 (spot 34 5) (B02 34) (B01 34) (R 34 5) (R 33 5) (J 34 5)
private theorem sAt33From0 : every (fun i => sAt33 (0+i)) 445 = true := by decide +kernel
theorem o33 : test 2 1 B02 B01 R J 33 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt33 0 445 (show every sAt33 0 = true from rfl) sAt33From0)⟩,(@stitch mAt33 640 254 (@stitch mAt33 320 320 (@stitch mAt33 0 320 (show every mAt33 0 = true from rfl) mAt33From0) mAt33From320) mAt33From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
