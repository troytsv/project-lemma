import Numeric
import Mathlib.Data.Nat.Prime.Basic

namespace Prime019

private def anchoredBad (p : ℕ) (ys : List ℕ) : Bool :=
  badAP p (0 :: 1 :: ys)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSmall :
    (List.range 18).all (fun p =>
      if Nat.Prime p then (tails p 4 2).all (anchoredBad p) else true) = true := by
  decide +kernel

theorem no_normalized_through17 {p : ℕ} (hprime : p.Prime) (hp : p ≤ 17)
    {ys : List ℕ} (hys : ys ∈ tails p 4 2) : badAP p (0 :: 1 :: ys) = true := by
  have h := List.all_eq_true.mp checkedSmall p (List.mem_range.mpr (by omega))
  simp only [hprime, ite_true] at h
  exact List.all_eq_true.mp h ys hys

/-- The normalized minimizers, with translations and nonzero scalars applied to the winner. -/
def shapes23 : List (ℕ × ℕ × List ℕ) :=
  [(4, 22, [0, 1, 3, 4, 11, 16]),
   (17, 9, [0, 1, 3, 7, 17, 21]),
   (9, 21, [0, 1, 3, 7, 9, 10]),
   (8, 16, [0, 1, 3, 8, 10, 11]),
   (14, 3, [0, 1, 3, 14, 16, 17]),
   (1, 17, [0, 1, 4, 6, 18, 20]),
   (13, 11, [0, 1, 5, 11, 13, 19]),
   (15, 8, [0, 1, 5, 11, 15, 16]),
   (6, 10, [0, 1, 5, 6, 13, 16]),
   (21, 3, [0, 1, 7, 8, 10, 21]),
   (18, 13, [0, 1, 8, 11, 18, 19]),
   (20, 1, [0, 1, 8, 13, 20, 21]),
   (9, 15, [0, 1, 8, 9, 13, 19]),
   (21, 16, [0, 1, 13, 14, 16, 21]),
   (15, 2, [0, 1, 14, 15, 17, 21])]

def verifyTail23 (ys : List ℕ) : Bool :=
  let xs := 0 :: 1 :: ys
  if badAP 23 xs then true else
    let c := valueCount 23 xs
    (decide (21 ≤ c)) && (!(c == 21) || shapes23.any (fun row => row.2.2 == xs))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked23 : (tails 23 4 2).all verifyTail23 = true := by decide +kernel

theorem normalized23 {ys : List ℕ} (hm : ys ∈ tails 23 4 2)
    (hf : badAP 23 (0 :: 1 :: ys) = false) :
    21 ≤ valueCount 23 (0 :: 1 :: ys) ∧
      (valueCount 23 (0 :: 1 :: ys) = 21 → ∃ t d, (t, d, 0 :: 1 :: ys) ∈ shapes23) := by
  have h := List.all_eq_true.mp checked23 ys hm
  simp only [verifyTail23, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun he => ?_⟩
  have hy : shapes23.any (fun row => row.2.2 == 0 :: 1 :: ys) = true := by
    simpa [he] using h.2
  obtain ⟨⟨t, d, xs⟩, hmem, hxs⟩ := List.any_eq_true.mp hy
  simp only [beq_iff_eq] at hxs
  exact ⟨t, d, hxs ▸ hmem⟩

end Prime019

