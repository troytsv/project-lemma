import WeftV0202Data
namespace Interval.Rotor.Weft.V0202
open Verify
set_option maxHeartbeats 0
set_option maxRecDepth 500000
private def mAt15 := maincheck coord 2 2 (spot 16 5) (B02 16) (B02 16) (R 16 5) (R 15 5) (J 16 5)
private theorem mAt15From0 : every (fun i => mAt15 (0+i)) 320 = true := by decide +kernel
private theorem mAt15From320 : every (fun i => mAt15 (320+i)) 224 = true := by decide +kernel
private def sAt15 := subcheck coord 2 2 (spot 16 5) (B02 16) (B02 16) (R 16 5) (R 15 5) (J 16 5)
private theorem sAt15From0 : every (fun i => sAt15 (0+i)) 520 = true := by decide +kernel
private theorem sAt15From520 : every (fun i => sAt15 (520+i)) 520 = true := by decide +kernel
private theorem sAt15From1040 : every (fun i => sAt15 (1040+i)) 167 = true := by decide +kernel
theorem o15 : test 2 2 B02 B02 R J 15 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt15 1040 167 (@stitch sAt15 520 520 (@stitch sAt15 0 520 (show every sAt15 0 = true from rfl) sAt15From0) sAt15From520) sAt15From1040)⟩,(@stitch mAt15 320 224 (@stitch mAt15 0 320 (show every mAt15 0 = true from rfl) mAt15From0) mAt15From320)⟩
  decide +kernel
private def mAt16 := maincheck coord 2 2 (spot 17 5) (B02 17) (B02 17) (R 17 5) (R 16 5) (J 17 5)
private theorem mAt16From0 : every (fun i => mAt16 (0+i)) 320 = true := by decide +kernel
private theorem mAt16From320 : every (fun i => mAt16 (320+i)) 237 = true := by decide +kernel
private def sAt16 := subcheck coord 2 2 (spot 17 5) (B02 17) (B02 17) (R 17 5) (R 16 5) (J 17 5)
private theorem sAt16From0 : every (fun i => sAt16 (0+i)) 520 = true := by decide +kernel
private theorem sAt16From520 : every (fun i => sAt16 (520+i)) 520 = true := by decide +kernel
private theorem sAt16From1040 : every (fun i => sAt16 (1040+i)) 234 = true := by decide +kernel
theorem o16 : test 2 2 B02 B02 R J 16 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt16 1040 234 (@stitch sAt16 520 520 (@stitch sAt16 0 520 (show every sAt16 0 = true from rfl) sAt16From0) sAt16From520) sAt16From1040)⟩,(@stitch mAt16 320 237 (@stitch mAt16 0 320 (show every mAt16 0 = true from rfl) mAt16From0) mAt16From320)⟩
  decide +kernel
private def mAt17 := maincheck coord 2 2 (spot 18 5) (B02 18) (B02 18) (R 18 5) (R 17 5) (J 18 5)
private theorem mAt17From0 : every (fun i => mAt17 (0+i)) 320 = true := by decide +kernel
private theorem mAt17From320 : every (fun i => mAt17 (320+i)) 224 = true := by decide +kernel
private def sAt17 := subcheck coord 2 2 (spot 18 5) (B02 18) (B02 18) (R 18 5) (R 17 5) (J 18 5)
private theorem sAt17From0 : every (fun i => sAt17 (0+i)) 520 = true := by decide +kernel
private theorem sAt17From520 : every (fun i => sAt17 (520+i)) 520 = true := by decide +kernel
private theorem sAt17From1040 : every (fun i => sAt17 (1040+i)) 167 = true := by decide +kernel
theorem o17 : test 2 2 B02 B02 R J 17 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt17 1040 167 (@stitch sAt17 520 520 (@stitch sAt17 0 520 (show every sAt17 0 = true from rfl) sAt17From0) sAt17From520) sAt17From1040)⟩,(@stitch mAt17 320 224 (@stitch mAt17 0 320 (show every mAt17 0 = true from rfl) mAt17From0) mAt17From320)⟩
  decide +kernel
private def mAt18 := maincheck coord 2 2 (spot 19 5) (B02 19) (B02 19) (R 19 5) (R 18 5) (J 19 5)
private theorem mAt18From0 : every (fun i => mAt18 (0+i)) 320 = true := by decide +kernel
private theorem mAt18From320 : every (fun i => mAt18 (320+i)) 237 = true := by decide +kernel
private def sAt18 := subcheck coord 2 2 (spot 19 5) (B02 19) (B02 19) (R 19 5) (R 18 5) (J 19 5)
private theorem sAt18From0 : every (fun i => sAt18 (0+i)) 520 = true := by decide +kernel
private theorem sAt18From520 : every (fun i => sAt18 (520+i)) 520 = true := by decide +kernel
private theorem sAt18From1040 : every (fun i => sAt18 (1040+i)) 234 = true := by decide +kernel
theorem o18 : test 2 2 B02 B02 R J 18 := by
  unfold test entry gate
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, (@stitch sAt18 1040 234 (@stitch sAt18 520 520 (@stitch sAt18 0 520 (show every sAt18 0 = true from rfl) sAt18From0) sAt18From520) sAt18From1040)⟩,(@stitch mAt18 320 237 (@stitch mAt18 0 320 (show every mAt18 0 = true from rfl) mAt18From0) mAt18From320)⟩
  decide +kernel
end Interval.Rotor.Weft.V0202
