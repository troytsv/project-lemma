import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt34 := maincheck coord 2 1 (spot 35 5) (B02 35) (B01 35) (R 35 5) (R 34 5) (J 35 5)
private theorem mAt34From0 : every (fun i => mAt34 (0+i)) 320 = true := by decide +kernel
private theorem mAt34From320 : every (fun i => mAt34 (320+i)) 320 = true := by decide +kernel
private theorem mAt34From640 : every (fun i => mAt34 (640+i)) 320 = true := by decide +kernel
private theorem mAt34From960 : every (fun i => mAt34 (960+i)) 18 = true := by decide +kernel
private def sAt34 := subcheck coord 2 1 (spot 35 5) (B02 35) (B01 35) (R 35 5) (R 34 5) (J 35 5)
private theorem sAt34From0 : every (fun i => sAt34 (0+i)) 496 = true := by decide +kernel
theorem o34 : test 2 1 B02 B01 R J 34 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt34 0 496 (show every sAt34 0 = true from rfl) sAt34From0)⟩,(@stitch mAt34 960 18 (@stitch mAt34 640 320 (@stitch mAt34 320 320 (@stitch mAt34 0 320 (show every mAt34 0 = true from rfl) mAt34From0) mAt34From320) mAt34From640) mAt34From960)⟩
  decide +kernel
private def mAt35 := maincheck coord 2 1 (spot 36 5) (B02 36) (B01 36) (R 36 5) (R 35 5) (J 36 5)
private theorem mAt35From0 : every (fun i => mAt35 (0+i)) 320 = true := by decide +kernel
private theorem mAt35From320 : every (fun i => mAt35 (320+i)) 320 = true := by decide +kernel
private theorem mAt35From640 : every (fun i => mAt35 (640+i)) 254 = true := by decide +kernel
private def sAt35 := subcheck coord 2 1 (spot 36 5) (B02 36) (B01 36) (R 36 5) (R 35 5) (J 36 5)
private theorem sAt35From0 : every (fun i => sAt35 (0+i)) 445 = true := by decide +kernel
theorem o35 : test 2 1 B02 B01 R J 35 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt35 0 445 (show every sAt35 0 = true from rfl) sAt35From0)⟩,(@stitch mAt35 640 254 (@stitch mAt35 320 320 (@stitch mAt35 0 320 (show every mAt35 0 = true from rfl) mAt35From0) mAt35From320) mAt35From640)⟩
  decide +kernel
private def mAt36 := maincheck coord 2 1 (spot 37 5) (B02 37) (B01 37) (R 37 5) (R 36 5) (J 37 5)
private theorem mAt36From0 : every (fun i => mAt36 (0+i)) 320 = true := by decide +kernel
private theorem mAt36From320 : every (fun i => mAt36 (320+i)) 320 = true := by decide +kernel
private theorem mAt36From640 : every (fun i => mAt36 (640+i)) 320 = true := by decide +kernel
private theorem mAt36From960 : every (fun i => mAt36 (960+i)) 18 = true := by decide +kernel
private def sAt36 := subcheck coord 2 1 (spot 37 5) (B02 37) (B01 37) (R 37 5) (R 36 5) (J 37 5)
private theorem sAt36From0 : every (fun i => sAt36 (0+i)) 496 = true := by decide +kernel
theorem o36 : test 2 1 B02 B01 R J 36 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt36 0 496 (show every sAt36 0 = true from rfl) sAt36From0)⟩,(@stitch mAt36 960 18 (@stitch mAt36 640 320 (@stitch mAt36 320 320 (@stitch mAt36 0 320 (show every mAt36 0 = true from rfl) mAt36From0) mAt36From320) mAt36From640) mAt36From960)⟩
  decide +kernel
private def mAt37 := maincheck coord 2 1 (spot 38 5) (B02 38) (B01 38) (R 38 5) (R 37 5) (J 38 5)
private theorem mAt37From0 : every (fun i => mAt37 (0+i)) 320 = true := by decide +kernel
private theorem mAt37From320 : every (fun i => mAt37 (320+i)) 320 = true := by decide +kernel
private theorem mAt37From640 : every (fun i => mAt37 (640+i)) 254 = true := by decide +kernel
private def sAt37 := subcheck coord 2 1 (spot 38 5) (B02 38) (B01 38) (R 38 5) (R 37 5) (J 38 5)
private theorem sAt37From0 : every (fun i => sAt37 (0+i)) 445 = true := by decide +kernel
theorem o37 : test 2 1 B02 B01 R J 37 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt37 0 445 (show every sAt37 0 = true from rfl) sAt37From0)⟩,(@stitch mAt37 640 254 (@stitch mAt37 320 320 (@stitch mAt37 0 320 (show every mAt37 0 = true from rfl) mAt37From0) mAt37From320) mAt37From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
