import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt14 := maincheck coord 15 14 (spot 15 5) (B15 15) (B14 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 320 = true := by decide +kernel
private theorem mAt14From960 : every (fun i => mAt14 (960+i)) 320 = true := by decide +kernel
private theorem mAt14From1280 : every (fun i => mAt14 (1280+i)) 226 = true := by decide +kernel
private def sAt14 := subcheck coord 15 14 (spot 15 5) (B15 15) (B14 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 520 = true := by decide +kernel
private theorem sAt14From520 : every (fun i => sAt14 (520+i)) 458 = true := by decide +kernel
theorem o14 : test 15 14 B15 B14 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 520 458 (@stitch sAt14 0 520 (show every sAt14 0 = true from rfl) sAt14From0) sAt14From520)⟩,(@stitch mAt14 1280 226 (@stitch mAt14 960 320 (@stitch mAt14 640 320 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640) mAt14From960) mAt14From1280)⟩
  decide +kernel
private def mAt15 := maincheck coord 15 14 (spot 16 5) (B15 16) (B14 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 320 = true := by decide +kernel
private theorem mAt15From640 : every (fun i => mAt15 (640+i)) 320 = true := by decide +kernel
private theorem mAt15From960 : every (fun i => mAt15 (960+i)) 320 = true := by decide +kernel
private theorem mAt15From1280 : every (fun i => mAt15 (1280+i)) 288 = true := by decide +kernel
private def sAt15 := subcheck coord 15 14 (spot 16 5) (B15 16) (B14 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 485 = true := by decide +kernel
theorem o15 : test 15 14 B15 B14 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 520 485 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520)⟩,(@stitch mAt15 1280 288 (@stitch mAt15 960 320 (@stitch mAt15 640 320 (@stitch mAt15 320 320 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320) mAt15From640) mAt15From960) mAt15From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
