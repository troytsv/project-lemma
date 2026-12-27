import WeftV1615Data
namespace Interval.Rotor.Weft.V1615
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 16 15 B16 B15 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 16 15 B16 B15 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 16 15 B16 B15 R J 2 := by
  unfold test entry; decide +kernel
private def mAt3 := maincheck coord 16 15 (spot 4 5) (B16 4) (B15 4) (R 4 5) (R 3 5) (J 4 5)
private theorem mAt3From0 : every (fun i => mAt3 (0+i)) 320 = true := by decide +kernel
private theorem mAt3From320 : every (fun i => mAt3 (320+i)) 320 = true := by decide +kernel
private theorem mAt3From640 : every (fun i => mAt3 (640+i)) 217 = true := by decide +kernel
private def sAt3 := subcheck coord 16 15 (spot 4 5) (B16 4) (B15 4) (R 4 5) (R 3 5) (J 4 5)
private theorem sAt3From0 : every (fun i => sAt3 (0+i)) 520 = true := by decide +kernel
private theorem sAt3From520 : every (fun i => sAt3 (520+i)) 488 = true := by decide +kernel
theorem o3 : test 16 15 B16 B15 R J 3 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt3 520 488 (@stitch sAt3 0 520 (show every sAt3 0 = true from rfl) sAt3From0) sAt3From520)⟩,(@stitch mAt3 640 217 (@stitch mAt3 320 320 (@stitch mAt3 0 320 (show every mAt3 0 = true from rfl) mAt3From0) mAt3From320) mAt3From640)⟩
  decide +kernel
private def mAt4 := maincheck coord 16 15 (spot 5 5) (B16 5) (B15 5) (R 5 5) (R 4 5) (J 5 5)
private theorem mAt4From0 : every (fun i => mAt4 (0+i)) 320 = true := by decide +kernel
private theorem mAt4From320 : every (fun i => mAt4 (320+i)) 320 = true := by decide +kernel
private theorem mAt4From640 : every (fun i => mAt4 (640+i)) 278 = true := by decide +kernel
private def sAt4 := subcheck coord 16 15 (spot 5 5) (B16 5) (B15 5) (R 5 5) (R 4 5) (J 5 5)
private theorem sAt4From0 : every (fun i => sAt4 (0+i)) 520 = true := by decide +kernel
private theorem sAt4From520 : every (fun i => sAt4 (520+i)) 426 = true := by decide +kernel
theorem o4 : test 16 15 B16 B15 R J 4 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt4 520 426 (@stitch sAt4 0 520 (show every sAt4 0 = true from rfl) sAt4From0) sAt4From520)⟩,(@stitch mAt4 640 278 (@stitch mAt4 320 320 (@stitch mAt4 0 320 (show every mAt4 0 = true from rfl) mAt4From0) mAt4From320) mAt4From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V1615
