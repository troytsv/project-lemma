import WeftV0505Data
namespace Interval.Rotor.Weft.V0505
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 5 5 B05 B05 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 5 5 B05 B05 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 5 5 B05 B05 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 5 5 B05 B05 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 5 5 B05 B05 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 5 5 B05 B05 R J 5 := by
  unfold test entry; decide +kernel
private def mAt6 := maincheck coord 5 5 (spot 7 5) (B05 7) (B05 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 159 = true := by decide +kernel
private def sAt6 := subcheck coord 5 5 (spot 7 5) (B05 7) (B05 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 173 = true := by decide +kernel
theorem o6 : test 5 5 B05 B05 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 1560 173 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560)⟩,(@stitch mAt6 320 159 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320)⟩
  decide +kernel
theorem o7 : test 5 5 B05 B05 R J 7 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0505
