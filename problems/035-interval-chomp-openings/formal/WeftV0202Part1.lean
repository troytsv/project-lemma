import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 2 2 B02 B02 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 2 2 B02 B02 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 2 2 B02 B02 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 2 2 B02 B02 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 2 2 B02 B02 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 2 2 B02 B02 R J 5 := by
  unfold test entry; decide +kernel
theorem o6 : test 2 2 B02 B02 R J 6 := by
  unfold test entry; decide +kernel
theorem o7 : test 2 2 B02 B02 R J 7 := by
  unfold test entry; decide +kernel
private def mAt8 := maincheck coord 2 2 (spot 9 5) (B02 9) (B02 9) (R 9 5) (R 8 5) (J 9 5)
private theorem mAt8From0 : every (fun i => mAt8 (0+i)) 320 = true := by decide +kernel
private theorem mAt8From320 : every (fun i => mAt8 (320+i)) 320 = true := by decide +kernel
private theorem mAt8From640 : every (fun i => mAt8 (640+i)) 93 = true := by decide +kernel
private def sAt8 := subcheck coord 2 2 (spot 9 5) (B02 9) (B02 9) (R 9 5) (R 8 5) (J 9 5)
private theorem sAt8From0 : every (fun i => sAt8 (0+i)) 520 = true := by decide +kernel
private theorem sAt8From520 : every (fun i => sAt8 (520+i)) 277 = true := by decide +kernel
theorem o8 : test 2 2 B02 B02 R J 8 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt8 520 277 (@stitch sAt8 0 520 (show every sAt8 0 = true from rfl) sAt8From0) sAt8From520)⟩,(@stitch mAt8 640 93 (@stitch mAt8 320 320 (@stitch mAt8 0 320 (show every mAt8 0 = true from rfl) mAt8From0) mAt8From320) mAt8From640)⟩
  decide +kernel
theorem o9 : test 2 2 B02 B02 R J 9 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0202
