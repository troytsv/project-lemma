import WeftV1514Data
namespace Interval.Rotor.Weft.V1514
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt10 := maincheck coord 15 14 (spot 11 5) (B15 11) (B14 11) (R 11 5) (R 10 5) (J 11 5)
private theorem mAt10From0 : every (fun i => mAt10 (0+i)) 320 = true := by decide +kernel
private theorem mAt10From320 : every (fun i => mAt10 (320+i)) 320 = true := by decide +kernel
private theorem mAt10From640 : every (fun i => mAt10 (640+i)) 320 = true := by decide +kernel
private theorem mAt10From960 : every (fun i => mAt10 (960+i)) 320 = true := by decide +kernel
private theorem mAt10From1280 : every (fun i => mAt10 (1280+i)) 208 = true := by decide +kernel
private def sAt10 := subcheck coord 15 14 (spot 11 5) (B15 11) (B14 11) (R 11 5) (R 10 5) (J 11 5)
private theorem sAt10From0 : every (fun i => sAt10 (0+i)) 520 = true := by decide +kernel
private theorem sAt10From520 : every (fun i => sAt10 (520+i)) 472 = true := by decide +kernel
theorem o10 : test 15 14 B15 B14 R J 10 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt10 520 472 (@stitch sAt10 0 520 (show every sAt10 0 = true from rfl) sAt10From0) sAt10From520)⟩,(@stitch mAt10 1280 208 (@stitch mAt10 960 320 (@stitch mAt10 640 320 (@stitch mAt10 320 320 (@stitch mAt10 0 320 (show every mAt10 0 = true from rfl) mAt10From0) mAt10From320) mAt10From640) mAt10From960) mAt10From1280)⟩
  decide +kernel
private def mAt11 := maincheck coord 15 14 (spot 12 5) (B15 12) (B14 12) (R 12 5) (R 11 5) (J 12 5)
private theorem mAt11From0 : every (fun i => mAt11 (0+i)) 320 = true := by decide +kernel
private theorem mAt11From320 : every (fun i => mAt11 (320+i)) 320 = true := by decide +kernel
private theorem mAt11From640 : every (fun i => mAt11 (640+i)) 320 = true := by decide +kernel
private theorem mAt11From960 : every (fun i => mAt11 (960+i)) 320 = true := by decide +kernel
private theorem mAt11From1280 : every (fun i => mAt11 (1280+i)) 242 = true := by decide +kernel
private def sAt11 := subcheck coord 15 14 (spot 12 5) (B15 12) (B14 12) (R 12 5) (R 11 5) (J 12 5)
private theorem sAt11From0 : every (fun i => sAt11 (0+i)) 520 = true := by decide +kernel
private theorem sAt11From520 : every (fun i => sAt11 (520+i)) 494 = true := by decide +kernel
theorem o11 : test 15 14 B15 B14 R J 11 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt11 520 494 (@stitch sAt11 0 520 (show every sAt11 0 = true from rfl) sAt11From0) sAt11From520)⟩,(@stitch mAt11 1280 242 (@stitch mAt11 960 320 (@stitch mAt11 640 320 (@stitch mAt11 320 320 (@stitch mAt11 0 320 (show every mAt11 0 = true from rfl) mAt11From0) mAt11From320) mAt11From640) mAt11From960) mAt11From1280)⟩
  decide +kernel
end Interval.Rotor.Weft.V1514
