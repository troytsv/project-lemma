import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt38 := maincheck coord 2 1 (spot 39 5) (B02 39) (B01 39) (R 39 5) (R 38 5) (J 39 5)
private theorem mAt38From0 : every (fun i => mAt38 (0+i)) 320 = true := by decide +kernel
private theorem mAt38From320 : every (fun i => mAt38 (320+i)) 320 = true := by decide +kernel
private theorem mAt38From640 : every (fun i => mAt38 (640+i)) 320 = true := by decide +kernel
private theorem mAt38From960 : every (fun i => mAt38 (960+i)) 15 = true := by decide +kernel
private def sAt38 := subcheck coord 2 1 (spot 39 5) (B02 39) (B01 39) (R 39 5) (R 38 5) (J 39 5)
private theorem sAt38From0 : every (fun i => sAt38 (0+i)) 496 = true := by decide +kernel
theorem o38 : test 2 1 B02 B01 R J 38 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt38 0 496 (show every sAt38 0 = true from rfl) sAt38From0)⟩,(@stitch mAt38 960 15 (@stitch mAt38 640 320 (@stitch mAt38 320 320 (@stitch mAt38 0 320 (show every mAt38 0 = true from rfl) mAt38From0) mAt38From320) mAt38From640) mAt38From960)⟩
  decide +kernel
private def mAt39 := maincheck coord 2 1 (spot 40 5) (B02 40) (B01 40) (R 40 5) (R 39 5) (J 40 5)
private theorem mAt39From0 : every (fun i => mAt39 (0+i)) 320 = true := by decide +kernel
private theorem mAt39From320 : every (fun i => mAt39 (320+i)) 320 = true := by decide +kernel
private theorem mAt39From640 : every (fun i => mAt39 (640+i)) 244 = true := by decide +kernel
private def sAt39 := subcheck coord 2 1 (spot 40 5) (B02 40) (B01 40) (R 40 5) (R 39 5) (J 40 5)
private theorem sAt39From0 : every (fun i => sAt39 (0+i)) 439 = true := by decide +kernel
theorem o39 : test 2 1 B02 B01 R J 39 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt39 0 439 (show every sAt39 0 = true from rfl) sAt39From0)⟩,(@stitch mAt39 640 244 (@stitch mAt39 320 320 (@stitch mAt39 0 320 (show every mAt39 0 = true from rfl) mAt39From0) mAt39From320) mAt39From640)⟩
  decide +kernel
theorem o40 : test 2 1 B02 B01 R J 40 := by
  unfold test entry; decide +kernel
theorem o41 : test 2 1 B02 B01 R J 41 := by
  unfold test entry; decide +kernel
theorem o42 : test 2 1 B02 B01 R J 42 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0201
