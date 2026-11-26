import AnchorAlignment
import RatioFamily

namespace CoverForty.DoubledAnchor
open Finset

/-- Twelve-block positive controls for the four fixed graphs. Bit zero is
residual vertex zero. The equal-pair array is relabeled from the historical
doubled sixteen-block construction; the other three use point exchanges. -/
def controls : Array (Array ℕ) :=
  #[#[3252698118, 16106143329, 51574766976, 55866130460, 16141664280, 206965407846, 206998454787, 206995587456, 8655487588, 16307569026, 51741327975, 207165078552],
   #[16106916924, 51552205884, 52358332608, 16156521216, 855834687, 64679313411, 1009794816, 16310796480, 222277926915, 206209563840, 257711604480, 206362951740],
   #[16121857037, 16220220, 16307479760, 51590488126, 51605674176, 206964360387, 215604396736, 207165069372, 16156558625, 16107051778, 51741427457, 206979490560],
   #[3237077004, 16121987265, 51572121344, 60230459440, 16525564976, 206795970766, 206813398023, 207098077954, 12902065352, 16207708932, 51943178445, 206711816242]]

def controlBlock (c : Fin 4) (i : Fin 12) : Finset (Fin 38) :=
  univ.filter fun w => ((controls.getD c.val #[]).getD i.val 0).testBit w.val

private theorem sizes : ∀ c i, (controlBlock c i).card = 12 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem pairs : ∀ c : Fin 4, ∀ x y : Fin 38,
    x ≠ y → (PublicationSpec.residualMask c x &&& PublicationSpec.residualMask c y) = 0 →
    ∃ i, x ∈ controlBlock c i ∧ y ∈ controlBlock c i := by decide +kernel

/-- Every one of the four graphs is coverable with twelve residual blocks.
Any covering of such a graph has at least eleven residual blocks. -/
theorem residual_bounds (c : Fin 4) : residualAt 12 (layout c) ∧
    ∀ b, residualAt b (layout c) → 11 ≤ b := by
  constructor
  · refine ⟨controlBlock c,fun i => (sizes c i).le,?_⟩
    intro x y ne dis
    apply pairs c x y ne
    exact (edge_agrees c x y).mp dis
  · intro b h
    have bound := ratio_lower (n := 4) (by decide) (lift_residual (layout_balanced c) h)
    omega

#print axioms residual_bounds

theorem fixed_bounds : PublicationSpec.fourResidualBounds := by
  intro c
  simpa only [residualAt,edge_agrees,PublicationSpec.residualCover] using residual_bounds c

#print axioms fixed_bounds
end CoverForty.DoubledAnchor
