import WeftV0504Data
namespace Interval.Rotor.Weft.V0504
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 5 4 B05 B04 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 5 4 B05 B04 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 5 4 B05 B04 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 5 4 B05 B04 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 5 4 B05 B04 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 5 4 B05 B04 R J 5 := by
  unfold test entry; decide +kernel
private def mAt6 := maincheck coord 5 4 (spot 7 5) (B05 7) (B04 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 107 = true := by decide +kernel
private def sAt6 := subcheck coord 5 4 (spot 7 5) (B05 7) (B04 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 453 = true := by decide +kernel
theorem o6 : test 5 4 B05 B04 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 1040 453 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040)⟩,(@stitch mAt6 640 107 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640)⟩
  decide +kernel
private def mAt7 := maincheck coord 5 4 (spot 8 5) (B05 8) (B04 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 5 = true := by decide +kernel
private def sAt7 := subcheck coord 5 4 (spot 8 5) (B05 8) (B04 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 130 = true := by decide +kernel
theorem o7 : test 5 4 B05 B04 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 1040 130 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040)⟩,(@stitch mAt7 640 5 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0504
