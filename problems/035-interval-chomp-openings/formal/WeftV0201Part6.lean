import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt26 := maincheck coord 2 1 (spot 27 5) (B02 27) (B01 27) (R 27 5) (R 26 5) (J 27 5)
private theorem mAt26From0 : every (fun i => mAt26 (0+i)) 320 = true := by decide +kernel
private theorem mAt26From320 : every (fun i => mAt26 (320+i)) 320 = true := by decide +kernel
private theorem mAt26From640 : every (fun i => mAt26 (640+i)) 320 = true := by decide +kernel
private theorem mAt26From960 : every (fun i => mAt26 (960+i)) 18 = true := by decide +kernel
private def sAt26 := subcheck coord 2 1 (spot 27 5) (B02 27) (B01 27) (R 27 5) (R 26 5) (J 27 5)
private theorem sAt26From0 : every (fun i => sAt26 (0+i)) 496 = true := by decide +kernel
theorem o26 : test 2 1 B02 B01 R J 26 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt26 0 496 (show every sAt26 0 = true from rfl) sAt26From0)⟩,(@stitch mAt26 960 18 (@stitch mAt26 640 320 (@stitch mAt26 320 320 (@stitch mAt26 0 320 (show every mAt26 0 = true from rfl) mAt26From0) mAt26From320) mAt26From640) mAt26From960)⟩
  decide +kernel
private def mAt27 := maincheck coord 2 1 (spot 28 5) (B02 28) (B01 28) (R 28 5) (R 27 5) (J 28 5)
private theorem mAt27From0 : every (fun i => mAt27 (0+i)) 320 = true := by decide +kernel
private theorem mAt27From320 : every (fun i => mAt27 (320+i)) 320 = true := by decide +kernel
private theorem mAt27From640 : every (fun i => mAt27 (640+i)) 254 = true := by decide +kernel
private def sAt27 := subcheck coord 2 1 (spot 28 5) (B02 28) (B01 28) (R 28 5) (R 27 5) (J 28 5)
private theorem sAt27From0 : every (fun i => sAt27 (0+i)) 445 = true := by decide +kernel
theorem o27 : test 2 1 B02 B01 R J 27 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt27 0 445 (show every sAt27 0 = true from rfl) sAt27From0)⟩,(@stitch mAt27 640 254 (@stitch mAt27 320 320 (@stitch mAt27 0 320 (show every mAt27 0 = true from rfl) mAt27From0) mAt27From320) mAt27From640)⟩
  decide +kernel
private def mAt28 := maincheck coord 2 1 (spot 29 5) (B02 29) (B01 29) (R 29 5) (R 28 5) (J 29 5)
private theorem mAt28From0 : every (fun i => mAt28 (0+i)) 320 = true := by decide +kernel
private theorem mAt28From320 : every (fun i => mAt28 (320+i)) 320 = true := by decide +kernel
private theorem mAt28From640 : every (fun i => mAt28 (640+i)) 320 = true := by decide +kernel
private theorem mAt28From960 : every (fun i => mAt28 (960+i)) 18 = true := by decide +kernel
private def sAt28 := subcheck coord 2 1 (spot 29 5) (B02 29) (B01 29) (R 29 5) (R 28 5) (J 29 5)
private theorem sAt28From0 : every (fun i => sAt28 (0+i)) 496 = true := by decide +kernel
theorem o28 : test 2 1 B02 B01 R J 28 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt28 0 496 (show every sAt28 0 = true from rfl) sAt28From0)⟩,(@stitch mAt28 960 18 (@stitch mAt28 640 320 (@stitch mAt28 320 320 (@stitch mAt28 0 320 (show every mAt28 0 = true from rfl) mAt28From0) mAt28From320) mAt28From640) mAt28From960)⟩
  decide +kernel
private def mAt29 := maincheck coord 2 1 (spot 30 5) (B02 30) (B01 30) (R 30 5) (R 29 5) (J 30 5)
private theorem mAt29From0 : every (fun i => mAt29 (0+i)) 320 = true := by decide +kernel
private theorem mAt29From320 : every (fun i => mAt29 (320+i)) 320 = true := by decide +kernel
private theorem mAt29From640 : every (fun i => mAt29 (640+i)) 254 = true := by decide +kernel
private def sAt29 := subcheck coord 2 1 (spot 30 5) (B02 30) (B01 30) (R 30 5) (R 29 5) (J 30 5)
private theorem sAt29From0 : every (fun i => sAt29 (0+i)) 445 = true := by decide +kernel
theorem o29 : test 2 1 B02 B01 R J 29 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt29 0 445 (show every sAt29 0 = true from rfl) sAt29From0)⟩,(@stitch mAt29 640 254 (@stitch mAt29 320 320 (@stitch mAt29 0 320 (show every mAt29 0 = true from rfl) mAt29From0) mAt29From320) mAt29From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
