module

public import Lemma040.Step

@[expose] public section

namespace Cov

open Std Lean.Grind
open Lean.Grind.AddCommMonoid Lean.Grind.NatModule Lean.Grind.OrderedAdd

namespace Scalar

variable {M : Type u} [NatModule M]

private theorem zeroSum (A : List Nat) : (A.map (fun _ => (0 : M))).sum = 0 := by
  induction A with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

private theorem interchange (a b c d : M) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm b c, ← add_assoc]

-- Take one dual multiplier out of the weighted column sum.
private theorem splitRow (A : List Nat) (w : Nat → M) (g : Nat → Nat) (a y : Nat) :
    (A.map (fun x => (coeff y x * a + g x) • w x)).sum =
      a • (A.map (fun x => coeff y x • w x)).sum +
      (A.map (fun x => g x • w x)).sum := by
  induction A with
  | nil => simp only [List.map_nil, List.sum_nil, nsmul_zero, add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, add_nsmul, Nat.mul_comm (coeff y x) a, mul_nsmul, nsmul_add, interchange]

variable [LE M] [IsPreorder M] [OrderedAdd M]

private theorem upper (A : List Nat) (w : Nat → M) (s : M) (B ys : List Nat)
    (hs : 0 ≤ s)
    (rows : ∀ y ∈ B, (A.map (fun x => coeff y x • w x)).sum ≤ (3 : Nat) • s) :
    (A.map (fun x => column B ys x • w x)).sum ≤ ys.sum • ((3 : Nat) • s) := by
  induction B generalizing ys with
  | nil =>
    simp only [column, zero_nsmul, zeroSum]
    exact nsmul_nonneg (nsmul_nonneg hs)
  | cons y B ih =>
    cases ys with
    | nil => simp only [column, zero_nsmul, zeroSum, List.sum_nil, le_refl]
    | cons a ys =>
      simp only [column_cons]
      rw [splitRow A w (column B ys) a y, List.sum_cons, add_nsmul]
      exact add_le_add (nsmul_le_nsmul (rows y (.head _)))
        (ih ys (fun z hz => rows z (.tail y hz)))

private theorem lower (A : List Nat) (w : Nat → M) (f : Nat → Nat) (d : Nat)
    (hw : ∀ x ∈ A, 0 ≤ w x) (hf : ∀ x ∈ A, d ≤ f x) :
    d • (A.map w).sum ≤ (A.map (fun x => f x • w x)).sum := by
  induction A with
  | nil => simp only [List.map_nil, List.sum_nil, nsmul_zero, le_refl]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [nsmul_add]
    exact add_le_add
      (nsmul_le_nsmul_of_le_of_le_of_nonneg (hf x (.head _)) (le_refl _) (hw x (.head _)))
      (ih (fun y hy => hw y (.tail x hy)) (fun y hy => hf y (.tail x hy)))

end Scalar

/-- A route covers every nonnegative feasible weighting strictly above the
threshold. This uses only ordered addition and repeated sums, so weights
need not be rational. Rows with zero weight still impose their constraints. -/
theorem Routes.coversScalar {p q A B} (h : Routes p q A B)
    {M : Type u} [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M]
    [LT M] [LawfulOrderLT M]
    (x : Nat) (gx : Good A x) (w : Nat → M) (s : M)
    (hw : ∀ y ∈ x :: A, 0 ≤ w y) (hs : 0 ≤ s)
    (rows : ∀ y ∈ x :: A, ((x :: A).map (fun z => coeff y z • w z)).sum ≤ (3 : Nat) • s)
    (strict : p • s < q • ((x :: A).map w).sum) :
    ∃ T ∈ B, Renamed (x :: A) T := by
  rcases h x gx with ⟨d, ys, cut⟩ | target
  · simp only [dual, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at cut
    obtain ⟨hd, _, budget, cover⟩ := cut
    have lo := Scalar.lower (x :: A) w (column (x :: A) ys) d hw cover
    have hi := Scalar.upper (x :: A) w s (x :: A) ys hs rows
    have bound := nsmul_le_nsmul (k := q) (le_trans lo hi)
    rw [← mul_nsmul q ys.sum, ← mul_nsmul (q * ys.sum) 3,
        Nat.mul_comm (q * ys.sum) 3, ← Nat.mul_assoc] at bound
    have cap : d • (q • ((x :: A).map w).sum) ≤ d • (p • s) := by
      rw [← mul_nsmul d q, Nat.mul_comm d q, mul_nsmul q d, ← mul_nsmul d p, Nat.mul_comm d p]
      exact le_trans bound (nsmul_le_nsmul_of_le_of_le_of_nonneg budget (le_refl s) hs)
    exact False.elim (not_lt_of_ge cap ((nsmul_lt_nsmul_iff d strict).mpr hd))
  · exact target

end Cov
