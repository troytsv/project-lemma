import Physical

namespace SixthCross
open Finset

private theorem separate {α : Type*} [DecidableEq α] (A B : Finset α) {u v : α} (h : u ≠ v) :
    Disjoint (A ×ˢ {u}) (B ×ˢ {v}) := by
  apply Finset.disjoint_left.mpr
  intro q hq hr
  exact h ((mem_singleton.mp (mem_product.mp hq).2).symm.trans (mem_singleton.mp (mem_product.mp hr).2))

theorem four_card {p : ℕ} [Fact p.Prime] (hp : 3 < p) (R B : Finset (ZMod p)) :
    ((((R ×ˢ {0}) ∪ (B.image (fun b => 2*b) ×ˢ {-1})) ∪
      (B.image (fun b => -b) ×ˢ {2})) ∪ {(0,1)} : Finset (ZMod p × ZMod p)).card =
    R.card + 2 * B.card + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Prime019.cast_inj_of_lt (p:=p) (a:=2) (b:=0) (by omega) (by omega) (by simpa using h)
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have := Prime019.cast_inj_of_lt (p:=p) (a:=3) (b:=0) (by omega) (by omega) (by simpa using h)
    omega
  have h0m : (0 : ZMod p) ≠ -1 := by simp
  have hm2 : (-1 : ZMod p) ≠ 2 := by intro h; apply h3; linear_combination -h
  have hm1 : (-1 : ZMod p) ≠ 1 := by intro h; apply h2; linear_combination -h
  have h21 : (2 : ZMod p) ≠ 1 := by intro h; apply (one_ne_zero (α := ZMod p)); linear_combination h
  have one : ({(0,1)} : Finset (ZMod p × ZMod p)) =
      (({0} : Finset (ZMod p)) ×ˢ ({1} : Finset (ZMod p))) := by simp
  rw [one,card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨separate _ _ zero_ne_one, separate _ _ hm1⟩,separate _ _ h21⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨separate _ _ h2.symm,separate _ _ hm2⟩),
    card_union_of_disjoint (separate _ _ h0m)]
  simp only [card_product, card_singleton, mul_one,
    card_image_of_injective _ (mul_right_injective₀ h2), card_image_of_injective _ neg_injective]
  omega

#print axioms four_card
end SixthCross
