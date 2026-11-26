import AnchorLayouts
import AnchorGroup
import PublicationSpec

namespace CoverForty.DoubledAnchor
open Finset

private theorem mask_agrees : ∀ c x, (layoutMasks c x).val = PublicationSpec.residualMask c x := by
  decide +kernel

private theorem disjoint_bits : ∀ a b : Mask,
    Disjoint (decode a) (decode b) ↔ (a.val &&& b.val) = 0 := by decide +kernel

theorem edge_agrees (c : Fin 4) (x y : Fin 38) : Disjoint (layout c x) (layout c y) ↔
    (PublicationSpec.residualMask c x &&& PublicationSpec.residualMask c y) = 0 := by
  simp only [layout,disjoint_bits,mask_agrees]

/-- Exact correspondence with the four fixed graphs defined separately in
the verification specification. -/
theorem four_fixed_graphs : PublicationSpec.fourLayoutReduction := by
  unfold PublicationSpec.fourLayoutReduction
  change Feasible 40 12 15 ↔ _
  rw [feasible_iff_four_layouts]
  simp only [residual,residualAt,edge_agrees]

example : PublicationSpec.tenGroupHigh := @ten_group_high
#print axioms four_fixed_graphs
/-- If the triple-signature point in graph zero uses at most one residual
block, every member of its opposite ten-point group has residual rank ≥ 4. -/
theorem triple_single_row {D : Fin 11 → Finset (Fin 38)}
    (cap : ∀ i, (D i).card ≤ 12)
    (cov : ∀ x y, x ≠ y → Disjoint (layout 0 x) (layout 0 y) → ∃ i, x ∈ D i ∧ y ∈ D i)
    (one : (Finset.univ.filter fun j => (0 : Fin 38) ∈ D j).card ≤ 1) :
    ∀ x : Fin 38, 28 ≤ x.val → 4 ≤ (Finset.univ.filter fun j => x ∈ D j).card := by
  let G := univ.filter fun x : Fin 38 => 28 ≤ x.val
  have size : G.card = 10 := by decide +kernel
  have edges : ∀ x ∈ G, ∀ y ∉ G, Disjoint (layout 0 x) (layout 0 y) := by decide +kernel
  have cross (x : Fin 38) (hx : x ∈ G) (y : Fin 38) (hy : y ∉ G) :=
    cov x y (fun eq => hy (eq ▸ hx)) (edges x hx y hy)
  have has : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,gu⟩ := has
  have z : (0 : Fin 38) ∉ G := by decide
  obtain ⟨j,_,zj⟩ := cross u gu 0 z
  have sub : G ⊆ D j := by
    intro w hw
    obtain ⟨k,wk,zk⟩ := cross w hw 0 z
    have eq : k = j := card_le_one.mp one _ (mem_filter.mpr ⟨mem_univ _,zk⟩)
      _ (mem_filter.mpr ⟨mem_univ _,zj⟩)
    exact eq ▸ wk
  have crowded : 7 ≤ (D j ∩ G).card := by rw [inter_eq_right.mpr sub,size]; decide
  intro x hx
  have gx : x ∈ G := mem_filter.mpr ⟨mem_univ _,hx⟩
  exact crowded_row_high cap size cross crowded gx (sub gx)

#print axioms triple_single_row
end CoverForty.DoubledAnchor
