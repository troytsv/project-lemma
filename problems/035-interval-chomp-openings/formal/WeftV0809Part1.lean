import WeftV0809Data
namespace Interval.Rotor.Weft.V0809
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o0 : test 8 9 B08 B08 R J 0 := by
  unfold test entry; decide +kernel
theorem o1 : test 8 9 B08 B08 R J 1 := by
  unfold test entry; decide +kernel
theorem o2 : test 8 9 B08 B08 R J 2 := by
  unfold test entry; decide +kernel
theorem o3 : test 8 9 B08 B08 R J 3 := by
  unfold test entry; decide +kernel
theorem o4 : test 8 9 B08 B08 R J 4 := by
  unfold test entry; decide +kernel
theorem o5 : test 8 9 B08 B08 R J 5 := by
  unfold test entry; decide +kernel
private def mAt6 := maincheck coord 8 9 (spot 7 5) (B08 7) (B08 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 249 = true := by decide +kernel
private def sAt6 := subcheck coord 8 9 (spot 7 5) (B08 7) (B08 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 520 = true := by decide +kernel
private theorem sAt6From1560 : every (fun i => sAt6 (1560+i)) 520 = true := by decide +kernel
private theorem sAt6From2080 : every (fun i => sAt6 (2080+i)) 181 = true := by decide +kernel
theorem o6 : test 8 9 B08 B08 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 2080 181 (@stitch sAt6 1560 520 (@stitch sAt6 1040 520 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040) sAt6From1560) sAt6From2080)⟩,(@stitch mAt6 0 249 (show every mAt6 0 = true from rfl) mAt6From0)⟩
  decide +kernel
end Interval.Rotor.Weft.V0809
