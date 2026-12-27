import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt16 := maincheck coord 15 14 (spot 17 5) (B15 17) (B14 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 320 = true := by decide +kernel
private theorem mAt16From640 : every (fun i => mAt16 (640+i)) 320 = true := by decide +kernel
private theorem mAt16From960 : every (fun i => mAt16 (960+i)) 320 = true := by decide +kernel
private theorem mAt16From1280 : every (fun i => mAt16 (1280+i)) 232 = true := by decide +kernel
private def sAt16 := subcheck coord 15 14 (spot 17 5) (B15 17) (B14 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 450 = true := by decide +kernel
theorem o16 : test 15 14 B15 B14 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 520 450 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520)⟩,(@stitch mAt16 1280 232 (@stitch mAt16 960 320 (@stitch mAt16 640 320 (@stitch mAt16 320 320 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320) mAt16From640) mAt16From960) mAt16From1280)⟩
  decide +kernel
private def mAt17 := maincheck coord 15 14 (spot 18 5) (B15 18) (B14 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 320 = true := by decide +kernel
private theorem mAt17From640 : every (fun i => mAt17 (640+i)) 320 = true := by decide +kernel
private theorem mAt17From960 : every (fun i => mAt17 (960+i)) 320 = true := by decide +kernel
private theorem mAt17From1280 : every (fun i => mAt17 (1280+i)) 164 = true := by decide +kernel
private def sAt17 := subcheck coord 15 14 (spot 18 5) (B15 18) (B14 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 368 = true := by decide +kernel
theorem o17 : test 15 14 B15 B14 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 520 368 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520)⟩,(@stitch mAt17 1280 164 (@stitch mAt17 960 320 (@stitch mAt17 640 320 (@stitch mAt17 320 320 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320) mAt17From640) mAt17From960) mAt17From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
