import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 15 14 B15 B14 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 15 14 B15 B14 R J 1 := by
  unfold test entry; decide +kernel
private def mAt2 := maincheck coord 15 14 (spot 3 5) (B15 3) (B14 3) (R 3 5) (R 2 5) (J 3 5)
private theorem mAt2From0 : every (fun i => mAt2 (0+i)) 320 = true := by decide +kernel
private theorem mAt2From320 : every (fun i => mAt2 (320+i)) 320 = true := by decide +kernel
private theorem mAt2From640 : every (fun i => mAt2 (640+i)) 320 = true := by decide +kernel
private theorem mAt2From960 : every (fun i => mAt2 (960+i)) 137 = true := by decide +kernel
private def sAt2 := subcheck coord 15 14 (spot 3 5) (B15 3) (B14 3) (R 3 5) (R 2 5) (J 3 5)
private theorem sAt2From0 : every (fun i => sAt2 (0+i)) 520 = true := by decide +kernel
private theorem sAt2From520 : every (fun i => sAt2 (520+i)) 171 = true := by decide +kernel
theorem o2 : test 15 14 B15 B14 R J 2 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt2 520 171 (@stitch sAt2 0 520 (show every sAt2 0 = true from rfl) sAt2From0) sAt2From520)⟩,(@stitch mAt2 960 137 (@stitch mAt2 640 320 (@stitch mAt2 320 320 (@stitch mAt2 0 320 (show every mAt2 0 = true from rfl) mAt2From0) mAt2From320) mAt2From640) mAt2From960)⟩
  decide +kernel
private def mAt3 := maincheck coord 15 14 (spot 4 5) (B15 4) (B14 4) (R 4 5) (R 3 5) (J 4 5)
private theorem mAt3From0 : every (fun i => mAt3 (0+i)) 320 = true := by decide +kernel
private theorem mAt3From320 : every (fun i => mAt3 (320+i)) 320 = true := by decide +kernel
private theorem mAt3From640 : every (fun i => mAt3 (640+i)) 320 = true := by decide +kernel
private theorem mAt3From960 : every (fun i => mAt3 (960+i)) 320 = true := by decide +kernel
private theorem mAt3From1280 : every (fun i => mAt3 (1280+i)) 139 = true := by decide +kernel
private def sAt3 := subcheck coord 15 14 (spot 4 5) (B15 4) (B14 4) (R 4 5) (R 3 5) (J 4 5)
private theorem sAt3From0 : every (fun i => sAt3 (0+i)) 520 = true := by decide +kernel
private theorem sAt3From520 : every (fun i => sAt3 (520+i)) 497 = true := by decide +kernel
theorem o3 : test 15 14 B15 B14 R J 3 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt3 520 497 (@stitch sAt3 0 520 (show every sAt3 0 = true from rfl) sAt3From0) sAt3From520)⟩,(@stitch mAt3 1280 139 (@stitch mAt3 960 320 (@stitch mAt3 640 320 (@stitch mAt3 320 320 (@stitch mAt3 0 320 (show every mAt3 0 = true from rfl) mAt3From0) mAt3From320) mAt3From640) mAt3From960) mAt3From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
