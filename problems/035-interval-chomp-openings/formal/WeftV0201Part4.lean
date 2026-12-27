import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt18 := maincheck coord 2 1 (spot 19 5) (B02 19) (B01 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 320 = true := by decide +kernel
private theorem mAt18From640 : every (fun i => mAt18 (640+i)) 320 = true := by decide +kernel
private theorem mAt18From960 : every (fun i => mAt18 (960+i)) 18 = true := by decide +kernel
private def sAt18 := subcheck coord 2 1 (spot 19 5) (B02 19) (B01 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 496 = true := by decide +kernel
theorem o18 : test 2 1 B02 B01 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 0 496 (show every sAt18 0 = true from rfl) sAt18From0)⟩,(@stitch mAt18 960 18 (@stitch mAt18 640 320 (@stitch mAt18 320 320 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320) mAt18From640) mAt18From960)⟩
  decide +kernel
private def mAt19 := maincheck coord 2 1 (spot 20 5) (B02 20) (B01 20) (R 20 5) (R 19 5) (J 20 5)
private theorem mAt19From0 : every (fun i => mAt19 (0+i)) 320 = true := by decide +kernel
private theorem mAt19From320 : every (fun i => mAt19 (320+i)) 320 = true := by decide +kernel
private theorem mAt19From640 : every (fun i => mAt19 (640+i)) 254 = true := by decide +kernel
private def sAt19 := subcheck coord 2 1 (spot 20 5) (B02 20) (B01 20) (R 20 5) (R 19 5) (J 20 5)
private theorem sAt19From0 : every (fun i => sAt19 (0+i)) 445 = true := by decide +kernel
theorem o19 : test 2 1 B02 B01 R J 19 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt19 0 445 (show every sAt19 0 = true from rfl) sAt19From0)⟩,(@stitch mAt19 640 254 (@stitch mAt19 320 320 (@stitch mAt19 0 320 (show every mAt19 0 = true from rfl) mAt19From0) mAt19From320) mAt19From640)⟩
  decide +kernel
private def mAt20 := maincheck coord 2 1 (spot 21 5) (B02 21) (B01 21) (R 21 5) (R 20 5) (J 21 5)
private theorem mAt20From0 : every (fun i => mAt20 (0+i)) 320 = true := by decide +kernel
private theorem mAt20From320 : every (fun i => mAt20 (320+i)) 320 = true := by decide +kernel
private theorem mAt20From640 : every (fun i => mAt20 (640+i)) 320 = true := by decide +kernel
private theorem mAt20From960 : every (fun i => mAt20 (960+i)) 18 = true := by decide +kernel
private def sAt20 := subcheck coord 2 1 (spot 21 5) (B02 21) (B01 21) (R 21 5) (R 20 5) (J 21 5)
private theorem sAt20From0 : every (fun i => sAt20 (0+i)) 496 = true := by decide +kernel
theorem o20 : test 2 1 B02 B01 R J 20 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt20 0 496 (show every sAt20 0 = true from rfl) sAt20From0)⟩,(@stitch mAt20 960 18 (@stitch mAt20 640 320 (@stitch mAt20 320 320 (@stitch mAt20 0 320 (show every mAt20 0 = true from rfl) mAt20From0) mAt20From320) mAt20From640) mAt20From960)⟩
  decide +kernel
private def mAt21 := maincheck coord 2 1 (spot 22 5) (B02 22) (B01 22) (R 22 5) (R 21 5) (J 22 5)
private theorem mAt21From0 : every (fun i => mAt21 (0+i)) 320 = true := by decide +kernel
private theorem mAt21From320 : every (fun i => mAt21 (320+i)) 320 = true := by decide +kernel
private theorem mAt21From640 : every (fun i => mAt21 (640+i)) 254 = true := by decide +kernel
private def sAt21 := subcheck coord 2 1 (spot 22 5) (B02 22) (B01 22) (R 22 5) (R 21 5) (J 22 5)
private theorem sAt21From0 : every (fun i => sAt21 (0+i)) 445 = true := by decide +kernel
theorem o21 : test 2 1 B02 B01 R J 21 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt21 0 445 (show every sAt21 0 = true from rfl) sAt21From0)⟩,(@stitch mAt21 640 254 (@stitch mAt21 320 320 (@stitch mAt21 0 320 (show every mAt21 0 = true from rfl) mAt21From0) mAt21From320) mAt21From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
