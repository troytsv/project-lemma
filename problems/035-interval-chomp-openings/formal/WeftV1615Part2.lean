import WeftV1615Data
namespace Interval.Rotor.Weft.V1615
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt5 := maincheck coord 16 15 (spot 6 5) (B16 6) (B15 6) (R 6 5) (R 5 5) (J 6 5)
private theorem mAt5From0 : every (fun i => mAt5 (0+i)) 320 = true := by decide +kernel
private theorem mAt5From320 : every (fun i => mAt5 (320+i)) 320 = true := by decide +kernel
private theorem mAt5From640 : every (fun i => mAt5 (640+i)) 128 = true := by decide +kernel
private def sAt5 := subcheck coord 16 15 (spot 6 5) (B16 6) (B15 6) (R 6 5) (R 5 5) (J 6 5)
private theorem sAt5From0 : every (fun i => sAt5 (0+i)) 520 = true := by decide +kernel
private theorem sAt5From520 : every (fun i => sAt5 (520+i)) 520 = true := by decide +kernel
private theorem sAt5From1040 : every (fun i => sAt5 (1040+i)) 29 = true := by decide +kernel
theorem o5 : test 16 15 B16 B15 R J 5 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt5 1040 29 (@stitch sAt5 520 520 (@stitch sAt5 0 520 (show every sAt5 0 = true from rfl) sAt5From0) sAt5From520) sAt5From1040)⟩,(@stitch mAt5 640 128 (@stitch mAt5 320 320 (@stitch mAt5 0 320 (show every mAt5 0 = true from rfl) mAt5From0) mAt5From320) mAt5From640)⟩
  decide +kernel
private def mAt6 := maincheck coord 16 15 (spot 7 5) (B16 7) (B15 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 79 = true := by decide +kernel
private def sAt6 := subcheck coord 16 15 (spot 7 5) (B16 7) (B15 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 428 = true := by decide +kernel
theorem o6 : test 16 15 B16 B15 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 520 428 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520)⟩,(@stitch mAt6 640 79 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640)⟩
  decide +kernel
theorem o7 : test 16 15 B16 B15 R J 7 := by
  unfold test entry; decide +kernel
theorem o8 : test 16 15 B16 B15 R J 8 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V1615
