import WeftV0809Data
namespace Interval.Rotor.Weft.V0809
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt13 := maincheck coord 8 9 (spot 14 5) (B08 14) (B08 14) (R 14 5) (R 13 5) (J 14 5)
private theorem mAt13From0 : every (fun i => mAt13 (0+i)) 227 = true := by decide +kernel
private def sAt13 := subcheck coord 8 9 (spot 14 5) (B08 14) (B08 14) (R 14 5) (R 13 5) (J 14 5)
private theorem sAt13From0 : every (fun i => sAt13 (0+i)) 520 = true := by decide +kernel
private theorem sAt13From520 : every (fun i => sAt13 (520+i)) 520 = true := by decide +kernel
private theorem sAt13From1040 : every (fun i => sAt13 (1040+i)) 520 = true := by decide +kernel
private theorem sAt13From1560 : every (fun i => sAt13 (1560+i)) 507 = true := by decide +kernel
theorem o13 : test 8 9 B08 B08 R J 13 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt13 1560 507 (@stitch sAt13 1040 520 (@stitch sAt13 520 520 (@stitch sAt13 0 520 (show every sAt13 0 = true from rfl) sAt13From0) sAt13From520) sAt13From1040) sAt13From1560)⟩,(@stitch mAt13 0 227 (show every mAt13 0 = true from rfl) mAt13From0)⟩
  decide +kernel
theorem o14 : test 8 9 B08 B08 R J 14 := by
  unfold test entry; decide +kernel
theorem o15 : test 8 9 B08 B08 R J 15 := by
  unfold test entry; decide +kernel
theorem o16 : test 8 9 B08 B08 R J 16 := by
  unfold test entry; decide +kernel
theorem o17 : test 8 9 B08 B08 R J 17 := by
  unfold test entry; decide +kernel
theorem o18 : test 8 9 B08 B08 R J 18 := by
  unfold test entry; decide +kernel
theorem o19 : test 8 9 B08 B08 R J 19 := by
  unfold test entry; decide +kernel
theorem o20 : test 8 9 B08 B08 R J 20 := by
  unfold test entry; decide +kernel
theorem o21 : test 8 9 B08 B08 R J 21 := by
  unfold test entry; decide +kernel
theorem o22 : test 8 9 B08 B08 R J 22 := by
  unfold test entry; decide +kernel
theorem o23 : test 8 9 B08 B08 R J 23 := by
  unfold test entry; decide +kernel
theorem o24 : test 8 9 B08 B08 R J 24 := by
  unfold test entry; decide +kernel
theorem o25 : test 8 9 B08 B08 R J 25 := by
  unfold test entry; decide +kernel
theorem o26 : test 8 9 B08 B08 R J 26 := by
  unfold test entry; decide +kernel
theorem o27 : test 8 9 B08 B08 R J 27 := by
  unfold test entry; decide +kernel
end Interval.Rotor.Weft.V0809
