module

public import Lemma039.LatinRealizeHalf
public import Lemma039.Credit

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {I E : Type*} [Fintype I] [Fintype E] {m p k n : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

omit [NeZero m] [Fact p.Prime] in
theorem block_eq (z : E → H m) (g : E → ℝ → ℝ) (q : H m × ZMod p)
    (u : E × ZMod p) :
    block T z g q u = (tieCount (symbols E T) (rowKey z g q) u : ℝ) := rfl

omit [NeZero m] in
theorem fullBlock_eq (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (u : E × ZMod p) :
    fullBlock z g b u =
      (tieCount (symbols E (LatinPhase.star p)) (fun v => key z g b v.1 v.2) u : ℝ) := rfl

omit [NeZero m] [Fact p.Prime] in
theorem row_block (z : E → H m) (g : E → ℝ → ℝ) (q : H m × ZMod p)
    (e : Fin n ≃ ↥(symbols E T)) (x : Fin n) :
    tieSize (fun y => rowKey z g q (e y)) x = block T z g q (e x) := by
  rw [tieSize,tied,block,natCast_card_filter,natCast_card_filter]
  exact enum_sum e (fun u => if rowKey z g q u = rowKey z g q (e x) then 1 else 0)

variable [DecidableEq E]

/-- Ties counted in the observed row itself. Z and D are in column units. -/
theorem realization (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T))
    (Z : Fin k → Fin n → ℝ) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (ht : ∀ r i x, block T z (g i) (R r) (C x) ≤ L)
    (hz : ∀ r i x, |(n:ℝ)*rowMid T z (g i) (R r) (C x)-Z r x| +
      (block T z (g i) (R r) (C x)-1)/2 ≤ D) :
    ∃ P : LatinGrid.Layout k n,
      (∃ a : Fin k → I × Bool, (∀ r, 0 < μ.w (a r).1) ∧ P = realize (pull z g R C) a) ∧
      (∀ r x, |((P r x).val:ℝ)+1/2-Z r x| ≤ D) ∧
      (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3 * midBill μ z g T +
        (k:ℝ)*n*L^2/2 + 2*D*Real.sqrt k*(n.choose 2) := by
  rw [← bill_eq μ z g R C]
  apply one_array μ (pull z g R C) Z hL hD
  · intro r i x
    unfold pull
    rw [row_block z (g i) (R r) C x]
    exact ht r i x
  · intro r i x
    unfold pull
    rw [row_mass z (g i) (R r) C x, row_block z (g i) (R r) C x]
    exact hz r i x

/-- A normalized estimate uniform across all common row draws suffices. -/
theorem by_midpoints (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T))
    (Z : Fin k → Fin n → ℝ) {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (ht : ∀ r i x, block T z (g i) (R r) (C x) ≤ L)
    (hz : ∀ r i x, |rowMid T z (g i) (R r) (C x)-Z r x| ≤ δ) :
    let D := (n:ℝ)*δ+(L-1)/2
    ∃ P : LatinGrid.Layout k n,
      (∃ a : Fin k → I × Bool, (∀ r, 0 < μ.w (a r).1) ∧ P = realize (pull z g R C) a) ∧
      (∀ r x, |((P r x).val:ℝ)+1/2-n*Z r x| ≤ D) ∧
      (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3 * midBill μ z g T +
        (k:ℝ)*n*L^2/2 + 2*D*Real.sqrt k*(n.choose 2) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hD := add_nonneg (mul_nonneg hn hδ)
    (div_nonneg (sub_nonneg.mpr hL) (by norm_num : (0:ℝ) ≤ 2))
  apply realization μ z g R C (fun r x => n*Z r x) (zero_le_one.trans hL) hD ht
  intro r i x
  rw [← mul_sub, abs_mul, abs_of_nonneg hn]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz r i x) hn)
    (div_le_div_of_nonneg_right (sub_le_sub_right (ht r i x) 1) (by norm_num))

end LatinRealize
