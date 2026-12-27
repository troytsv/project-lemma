import WeftV0505Data
namespace Interval.Rotor.Weft.V0505
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt12 := maincheck coord 5 5 (spot 13 5) (B05 13) (B05 13) (R 13 5) (R 12 5) (J 13 5)
private theorem mAt12From0 : every (fun i => mAt12 (0+i)) 320 = true := by decide +kernel
private theorem mAt12From320 : every (fun i => mAt12 (320+i)) 320 = true := by decide +kernel
private theorem mAt12From640 : every (fun i => mAt12 (640+i)) 57 = true := by decide +kernel
private def sAt12 := subcheck coord 5 5 (spot 13 5) (B05 13) (B05 13) (R 13 5) (R 12 5) (J 13 5)
private theorem sAt12From0 : every (fun i => sAt12 (0+i)) 520 = true := by decide +kernel
private theorem sAt12From520 : every (fun i => sAt12 (520+i)) 520 = true := by decide +kernel
private theorem sAt12From1040 : every (fun i => sAt12 (1040+i)) 137 = true := by decide +kernel
theorem o12 : test 5 5 B05 B05 R J 12 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt12 1040 137 (@stitch sAt12 520 520 (@stitch sAt12 0 520 (show every sAt12 0 = true from rfl) sAt12From0) sAt12From520) sAt12From1040)⟩,(@stitch mAt12 640 57 (@stitch mAt12 320 320 (@stitch mAt12 0 320 (show every mAt12 0 = true from rfl) mAt12From0) mAt12From320) mAt12From640)⟩
  decide +kernel
theorem o13 : test 5 5 B05 B05 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 5 5 B05 B05 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 5 5 B05 B05 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 5 5 B05 B05 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 5 5 B05 B05 R J 17 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0505
