module

public import Lemma039.LatinRealizeJoin

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {I E : Type*} [Fintype I] [Fintype E] {m p k n : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

/-- Fixed normalized cell reference, sampled at the product in the actual row. -/
def reference (U : H m → E → ZMod p → ℝ) (R : Fin k ≃ ↥(rows m T))
    (C : Fin n ≃ ↥(symbols E T)) (r : Fin k) (x : Fin n) : ℝ :=
  U (R r).val.1 (C x).val.1 ((R r).val.2 * (C x).val.2)

omit [NeZero m] in
theorem column_error {A : ℝ} (hT : Transversal T) (C : Fin n ≃ ↥(symbols E T)) :
    (n:ℝ)*(A/width p) = (Fintype.card E:ℝ)*A/2 := by
  have h := hT.symbol_count (E := E)
  rw [size_eq C] at h
  have hw := width_pos (Fact.out : p.Prime).one_lt
  field_simp
  linarith only [congrArg (fun u : ℝ => u*A) h]

variable [DecidableEq E] [Nonempty E]

/-- Consume a full-pool tie cap and a midpoint estimate uniform in the same
    calibration index. No closeness or count assumption on realized ranks. -/
theorem from_pool (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T))
    (U : H m → E → ZMod p → ℝ) {A : ℝ} (hA : 0 ≤ A)
    {τ : E → E} (hc : ∀ i, Compatible τ z (g i)) (hT : Transversal T)
    (ht : ∀ i b (u : E × ZMod p),
      (tieCount (symbols E (LatinPhase.star p)) (fun v => key z (g i) b v.1 v.2) u : ℝ)
        ≤ 2*(Fintype.card E:ℝ))
    (hu : ∀ i, ∀ b ∈ L m, ∀ a, ∀ s : ZMod p, s ≠ 0 →
      |mid z (g i) b a s - U b a s| ≤ A / width p) :
    let M := (Fintype.card E : ℝ)
    let D := M*A/2+(M-1)/2
    let Z := fun r x => (n:ℝ)*reference U R C r x
    (∀ (ω : Fin k → I × Bool) r x,
      |((realize (pull z g R C) ω r x).val:ℝ)+1/2-Z r x| ≤ D) ∧
    ∃ P : LatinGrid.Layout k n,
      (∃ ω : Fin k → I × Bool, (∀ r, 0 < μ.w (ω r).1) ∧ P = realize (pull z g R C) ω) ∧
      (∀ r x, |((P r x).val:ℝ)+1/2-Z r x| ≤ D) ∧
      (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3 * midBill μ z g T +
        (k:ℝ)*n*M^2/2 + 2*D*Real.sqrt k*(n.choose 2) := by
  let M := (Fintype.card E : ℝ)
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have t (r : Fin k) (i : I) (x : Fin n) :
      block T z (g i) (R r) (C x) ≤ M := by
    have hj : (R r).val.2 ∈ T := (mem_product.mp (R r).property).2
    have he := twice_block (hc i) hT hj (R r).val.1 (C x).val.1 (C x).val.2
    rw [fullBlock_eq] at he
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    exact he.trans_le (ht i _ _)
  have u (r : Fin k) (i : I) (x : Fin n) :
      |rowMid T z (g i) (R r) (C x)-reference U R C r x| ≤ A/width p := by
    obtain ⟨hb,hj⟩ := mem_product.mp (show (R r).val ∈ L m ×ˢ T from (R r).property)
    have hx : (C x).val.2 ∈ T := (mem_product.mp (C x).property).2
    have he : rowMid T z (g i) (R r) (C x) =
        mid z (g i) (R r).val.1 (C x).val.1 ((R r).val.2*(C x).val.2) :=
      (hc i).row_mid hT hj _ _ _
    rw [he]
    exact hu i _ hb _ _ (mul_ne_zero (hT.ne_zero hj) (hT.ne_zero hx))
  constructor
  · have h : Tight (pull z g R C) (fun r x => (n:ℝ)*reference U R C r x)
        (M*A/2+(M-1)/2) := by
      intro r i x
      unfold pull
      rw [row_mass z (g i) (R r) C x, row_block z (g i) (R r) C x,
        ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact add_le_add ((mul_le_mul_of_nonneg_left (u r i x) (Nat.cast_nonneg n)).trans_eq
        (column_error hT C)) (div_le_div_of_nonneg_right
          (sub_le_sub_right (t r i x) 1) (by norm_num))
    exact stays h
  · have res := by_midpoints μ z g R C (reference U R C) hM (div_nonneg hA hw.le) t u
    rw [column_error hT C] at res
    exact res

end LatinRealize
