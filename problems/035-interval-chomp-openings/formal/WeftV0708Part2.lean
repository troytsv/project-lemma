import WeftV0708Data
namespace Interval.Rotor.Weft.V0708
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem o13 : test 7 8 B07 B07 R J 13 := by
  unfold test entry; decide +kernel
theorem o14 : test 7 8 B07 B07 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 7 8 B07 B07 R J 15 := by
  unfold test entry; decide +kernel
private def mAt16 := maincheck coord 7 8 (spot 17 5) (B07 17) (B07 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 212 = true := by decide +kernel
private def sAt16 := subcheck coord 7 8 (spot 17 5) (B07 17) (B07 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 520 = true := by decide +kernel
private theorem sAt16From1560 : every (fun i => sAt16 (1560+i)) 388 = true := by decide +kernel
theorem o16 : test 7 8 B07 B07 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 1560 388 (@stitch sAt16 1040 520 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040) sAt16From1560)⟩,(@stitch mAt16 0 212 (show every mAt16 0 = true from rfl) mAt16From0)⟩
  decide +kernel
theorem o17 : test 7 8 B07 B07 R J 17 := by
  unfold test entry; decide +kernel
theorem o18 : test 7 8 B07 B07 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 7 8 B07 B07 R J 19 := by
  unfold test entry; decide +kernel
theorem o20 : test 7 8 B07 B07 R J 20 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0708
