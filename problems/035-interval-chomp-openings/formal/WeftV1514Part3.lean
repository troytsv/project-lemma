import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt6 := maincheck coord 15 14 (spot 7 5) (B15 7) (B14 7) (R 7 5) (R 6 5) (J 7 5)
private theorem mAt6From0 : every (fun i => mAt6 (0+i)) 320 = true := by decide +kernel
private theorem mAt6From320 : every (fun i => mAt6 (320+i)) 320 = true := by decide +kernel
private theorem mAt6From640 : every (fun i => mAt6 (640+i)) 320 = true := by decide +kernel
private theorem mAt6From960 : every (fun i => mAt6 (960+i)) 320 = true := by decide +kernel
private theorem mAt6From1280 : every (fun i => mAt6 (1280+i)) 320 = true := by decide +kernel
private theorem mAt6From1600 : every (fun i => mAt6 (1600+i)) 21 = true := by decide +kernel
private def sAt6 := subcheck coord 15 14 (spot 7 5) (B15 7) (B14 7) (R 7 5) (R 6 5) (J 7 5)
private theorem sAt6From0 : every (fun i => sAt6 (0+i)) 520 = true := by decide +kernel
private theorem sAt6From520 : every (fun i => sAt6 (520+i)) 520 = true := by decide +kernel
private theorem sAt6From1040 : every (fun i => sAt6 (1040+i)) 58 = true := by decide +kernel
theorem o6 : test 15 14 B15 B14 R J 6 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt6 1040 58 (@stitch sAt6 520 520 (@stitch sAt6 0 520 (show every sAt6 0 = true from rfl) sAt6From0) sAt6From520) sAt6From1040)⟩,(@stitch mAt6 1600 21 (@stitch mAt6 1280 320 (@stitch mAt6 960 320 (@stitch mAt6 640 320 (@stitch mAt6 320 320 (@stitch mAt6 0 320 (show every mAt6 0 = true from rfl) mAt6From0) mAt6From320) mAt6From640) mAt6From960) mAt6From1280) mAt6From1600)⟩
  decide +kernel
private def mAt7 := maincheck coord 15 14 (spot 8 5) (B15 8) (B14 8) (R 8 5) (R 7 5) (J 8 5)
private theorem mAt7From0 : every (fun i => mAt7 (0+i)) 320 = true := by decide +kernel
private theorem mAt7From320 : every (fun i => mAt7 (320+i)) 320 = true := by decide +kernel
private theorem mAt7From640 : every (fun i => mAt7 (640+i)) 320 = true := by decide +kernel
private theorem mAt7From960 : every (fun i => mAt7 (960+i)) 320 = true := by decide +kernel
private theorem mAt7From1280 : every (fun i => mAt7 (1280+i)) 320 = true := by decide +kernel
private theorem mAt7From1600 : every (fun i => mAt7 (1600+i)) 11 = true := by decide +kernel
private def sAt7 := subcheck coord 15 14 (spot 8 5) (B15 8) (B14 8) (R 8 5) (R 7 5) (J 8 5)
private theorem sAt7From0 : every (fun i => sAt7 (0+i)) 520 = true := by decide +kernel
private theorem sAt7From520 : every (fun i => sAt7 (520+i)) 520 = true := by decide +kernel
private theorem sAt7From1040 : every (fun i => sAt7 (1040+i)) 58 = true := by decide +kernel
theorem o7 : test 15 14 B15 B14 R J 7 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt7 1040 58 (@stitch sAt7 520 520 (@stitch sAt7 0 520 (show every sAt7 0 = true from rfl) sAt7From0) sAt7From520) sAt7From1040)⟩,(@stitch mAt7 1600 11 (@stitch mAt7 1280 320 (@stitch mAt7 960 320 (@stitch mAt7 640 320 (@stitch mAt7 320 320 (@stitch mAt7 0 320 (show every mAt7 0 = true from rfl) mAt7From0) mAt7From320) mAt7From640) mAt7From960) mAt7From1280) mAt7From1600)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
