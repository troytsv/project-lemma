import WeftV0201Data
namespace Interval.Rotor.Weft.V0201
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt22 := maincheck coord 2 1 (spot 23 5) (B02 23) (B01 23) (R 23 5) (R 22 5) (J 23 5)
private theorem mAt22From0 : every (fun i => mAt22 (0+i)) 320 = true := by decide +kernel
private theorem mAt22From320 : every (fun i => mAt22 (320+i)) 320 = true := by decide +kernel
private theorem mAt22From640 : every (fun i => mAt22 (640+i)) 320 = true := by decide +kernel
private theorem mAt22From960 : every (fun i => mAt22 (960+i)) 18 = true := by decide +kernel
private def sAt22 := subcheck coord 2 1 (spot 23 5) (B02 23) (B01 23) (R 23 5) (R 22 5) (J 23 5)
private theorem sAt22From0 : every (fun i => sAt22 (0+i)) 496 = true := by decide +kernel
theorem o22 : test 2 1 B02 B01 R J 22 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt22 0 496 (show every sAt22 0 = true from rfl) sAt22From0)⟩,(@stitch mAt22 960 18 (@stitch mAt22 640 320 (@stitch mAt22 320 320 (@stitch mAt22 0 320 (show every mAt22 0 = true from rfl) mAt22From0) mAt22From320) mAt22From640) mAt22From960)⟩
  decide +kernel
private def mAt23 := maincheck coord 2 1 (spot 24 5) (B02 24) (B01 24) (R 24 5) (R 23 5) (J 24 5)
private theorem mAt23From0 : every (fun i => mAt23 (0+i)) 320 = true := by decide +kernel
private theorem mAt23From320 : every (fun i => mAt23 (320+i)) 320 = true := by decide +kernel
private theorem mAt23From640 : every (fun i => mAt23 (640+i)) 254 = true := by decide +kernel
private def sAt23 := subcheck coord 2 1 (spot 24 5) (B02 24) (B01 24) (R 24 5) (R 23 5) (J 24 5)
private theorem sAt23From0 : every (fun i => sAt23 (0+i)) 445 = true := by decide +kernel
theorem o23 : test 2 1 B02 B01 R J 23 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt23 0 445 (show every sAt23 0 = true from rfl) sAt23From0)⟩,(@stitch mAt23 640 254 (@stitch mAt23 320 320 (@stitch mAt23 0 320 (show every mAt23 0 = true from rfl) mAt23From0) mAt23From320) mAt23From640)⟩
  decide +kernel
private def mAt24 := maincheck coord 2 1 (spot 25 5) (B02 25) (B01 25) (R 25 5) (R 24 5) (J 25 5)
private theorem mAt24From0 : every (fun i => mAt24 (0+i)) 320 = true := by decide +kernel
private theorem mAt24From320 : every (fun i => mAt24 (320+i)) 320 = true := by decide +kernel
private theorem mAt24From640 : every (fun i => mAt24 (640+i)) 320 = true := by decide +kernel
private theorem mAt24From960 : every (fun i => mAt24 (960+i)) 18 = true := by decide +kernel
private def sAt24 := subcheck coord 2 1 (spot 25 5) (B02 25) (B01 25) (R 25 5) (R 24 5) (J 25 5)
private theorem sAt24From0 : every (fun i => sAt24 (0+i)) 496 = true := by decide +kernel
theorem o24 : test 2 1 B02 B01 R J 24 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt24 0 496 (show every sAt24 0 = true from rfl) sAt24From0)⟩,(@stitch mAt24 960 18 (@stitch mAt24 640 320 (@stitch mAt24 320 320 (@stitch mAt24 0 320 (show every mAt24 0 = true from rfl) mAt24From0) mAt24From320) mAt24From640) mAt24From960)⟩
  decide +kernel
private def mAt25 := maincheck coord 2 1 (spot 26 5) (B02 26) (B01 26) (R 26 5) (R 25 5) (J 26 5)
private theorem mAt25From0 : every (fun i => mAt25 (0+i)) 320 = true := by decide +kernel
private theorem mAt25From320 : every (fun i => mAt25 (320+i)) 320 = true := by decide +kernel
private theorem mAt25From640 : every (fun i => mAt25 (640+i)) 254 = true := by decide +kernel
private def sAt25 := subcheck coord 2 1 (spot 26 5) (B02 26) (B01 26) (R 26 5) (R 25 5) (J 26 5)
private theorem sAt25From0 : every (fun i => sAt25 (0+i)) 445 = true := by decide +kernel
theorem o25 : test 2 1 B02 B01 R J 25 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt25 0 445 (show every sAt25 0 = true from rfl) sAt25From0)⟩,(@stitch mAt25 640 254 (@stitch mAt25 320 320 (@stitch mAt25 0 320 (show every mAt25 0 = true from rfl) mAt25From0) mAt25From320) mAt25From640)⟩
  decide +kernel
end Interval.Rotor.Weft.V0201
