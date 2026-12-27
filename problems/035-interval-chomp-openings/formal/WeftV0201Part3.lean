import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt14 := maincheck coord 2 1 (spot 15 5) (B02 15) (B01 15) (R 15 5) (R 14 5) (J 15 5)
private theorem mAt14From0 : every (fun i => mAt14 (0+i)) 320 = true := by decide +kernel
private theorem mAt14From320 : every (fun i => mAt14 (320+i)) 320 = true := by decide +kernel
private theorem mAt14From640 : every (fun i => mAt14 (640+i)) 245 = true := by decide +kernel
private def sAt14 := subcheck coord 2 1 (spot 15 5) (B02 15) (B01 15) (R 15 5) (R 14 5) (J 15 5)
private theorem sAt14From0 : every (fun i => sAt14 (0+i)) 447 = true := by decide +kernel
theorem o14 : test 2 1 B02 B01 R J 14 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt14 0 447 (show every sAt14 0 = true from rfl) sAt14From0)⟩,(@stitch mAt14 640 245 (@stitch mAt14 320 320 (@stitch mAt14 0 320 (show every mAt14 0 = true from rfl) mAt14From0) mAt14From320) mAt14From640)⟩
  decide +kernel
private def mAt15 := maincheck coord 2 1 (spot 16 5) (B02 16) (B01 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 320 = true := by decide +kernel
private theorem mAt15From640 : every (fun i => mAt15 (640+i)) 254 = true := by decide +kernel
private def sAt15 := subcheck coord 2 1 (spot 16 5) (B02 16) (B01 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 445 = true := by decide +kernel
theorem o15 : test 2 1 B02 B01 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 0 445 (show every sAt15 0 = true from rfl) sAt15From0)⟩,(@stitch mAt15 640 254 (@stitch mAt15 320 320 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320) mAt15From640)⟩
  decide +kernel
private def mAt16 := maincheck coord 2 1 (spot 17 5) (B02 17) (B01 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 320 = true := by decide +kernel
private theorem mAt16From640 : every (fun i => mAt16 (640+i)) 320 = true := by decide +kernel
private theorem mAt16From960 : every (fun i => mAt16 (960+i)) 18 = true := by decide +kernel
private def sAt16 := subcheck coord 2 1 (spot 17 5) (B02 17) (B01 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 496 = true := by decide +kernel
theorem o16 : test 2 1 B02 B01 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 0 496 (show every sAt16 0 = true from rfl) sAt16From0)⟩,(@stitch mAt16 960 18 (@stitch mAt16 640 320 (@stitch mAt16 320 320 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320) mAt16From640) mAt16From960)⟩
  decide +kernel
private def mAt17 := maincheck coord 2 1 (spot 18 5) (B02 18) (B01 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 320 = true := by decide +kernel
private theorem mAt17From640 : every (fun i => mAt17 (640+i)) 254 = true := by decide +kernel
private def sAt17 := subcheck coord 2 1 (spot 18 5) (B02 18) (B01 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 445 = true := by decide +kernel
theorem o17 : test 2 1 B02 B01 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 0 445 (show every sAt17 0 = true from rfl) sAt17From0)⟩,(@stitch mAt17 640 254 (@stitch mAt17 320 320 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320) mAt17From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
