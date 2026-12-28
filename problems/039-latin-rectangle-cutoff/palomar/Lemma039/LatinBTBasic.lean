module

public import Lemma039.LatinBTDiagonal
public import Lemma039.LatinBTFold
public import Lemma039.Labels

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m p : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

/-- Use the actual phase scores, before applying any profile or tie order. -/
def rawValue (r U : G m p) := score (theta r.1 U.1) (r.2 * U.2)
def rawTriple (U V W r : G m p) :=
  compareHalf (rawValue r U) (rawValue r V) (rawValue r W)
def basic (T : Finset (ZMod p)) (U V W : G m p) :=
  rowDataMean m T (rawTriple U V W)

theorem negate_entry (b : H m) (j : ZMod p) (U : G m p) :
    rawValue (-b,-j) U = rawValue (b,j) U := by
  simp only [rawValue, neg_mul, neg_score]

theorem basic_expand (hT : Transversal T) (U V W : G m p) :
    basic T U V W =
    (∑ r ∈ gridRows m p, rawTriple U V W r) / ((B m:ℝ)*width p) := by
  let g (j : ZMod p) := ∑ b ∈ L m, rawTriple U V W (b,j)
  have h (j : ZMod p) : g (-j) = g j := by
    unfold g
    rw [← sum_L_neg (fun b => rawTriple U V W (b,-j))]
    simp only [rawTriple, negate_entry]
  have he : 2 * (∑ r ∈ rows m T, rawTriple U V W r) =
      ∑ r ∈ gridRows m p, rawTriple U V W r := by
    rw [rows, gridRows, sum_product, sum_product, sum_comm, sum_comm (s := L m)]
    exact hT.sum_even g h
  rw [basic, rowDataMean, ← he, ← hT.row_count m, mul_div_mul_left _ _ (by norm_num)]

omit [NeZero m] in
theorem raw_angle (r X : G m p) : rawValue r X = folded (angle r X) := by
  rw [rawValue,score,angle,add_comm]

theorem signed_signal (r U W : G m p) :
    signedFold (angle r U) (angle r W) =
      signal r (W+W) - signal r (W+U) - signal r (W-U) := by
  rw [signedFold,saw_period (angle_add _ _ _),saw_period (angle_add _ _ _),
    saw_period (angle_sub _ _ _)]
  rfl

theorem raw_point (hp : m < p) (h5 : 5 ≤ p) (U V W : G m p)
    (hw : W.2 ≠ 0) {r : G m p} (hr : r ∈ gridRows m p) :
    1 - 2*rawTriple U V W r =
      (signal r (W+W) - signal r (W+U) - signal r (W-U)) *
      (signal r (W+W) - signal r (W+V) - signal r (W-V)) := by
  rw [rawTriple,raw_angle,raw_angle,raw_angle,compare_formula _ _ _ (twice_good hp h5 hr hw),
    signed_signal,signed_signal]
  ring

end LatinBetween
end
