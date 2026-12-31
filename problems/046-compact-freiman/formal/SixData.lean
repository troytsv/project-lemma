import SixClient

/- Figure 1 and the unordered pairs, with repetitions, in Section 1. -/
namespace SixData
set_option autoImplicit false
open SixModel

theorem points :
    (List.finRange 6).map (fun i => (label i, plane i 0, plane i 1)) =
    [(0,2,0), (3,0,1), (4,1,1), (5,2,1), (10,2,2), (16,3,3)] := by
  decide +kernel

theorem decode : ∀ i, plane i 0 + 5 * plane i 1 - 2 = label i := by
  decide +kernel

def sums : List Int :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 6).drop i.val).map fun j => label i + label j

theorem pair_list :
    sums.mergeSort (fun x y => decide (x ≤ y)) =
      [0,3,4,5,6,7,8,8,9,10,10,13,14,15,16,19,20,20,21,26,32] := by
  have sorted := List.pairwise_mergeSort (le := fun x y : Int => decide (x ≤ y))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) sums
  refine List.Perm.eq_of_pairwise ?_ sorted ?_ ?_
  · intro x y _ _ h₁ h₂
    exact Int.le_antisymm (of_decide_eq_true h₁) (of_decide_eq_true h₂)
  · decide +kernel
  · exact (List.mergeSort_perm sums _).trans (by decide +kernel)

theorem pair_counts : sums.length = 21 ∧ sums.eraseDups.length = 18 := by
  decide +kernel

theorem midpoints :
    label 1 + label 3 = 2 * label 2 ∧
    label 0 + label 4 = 2 * label 3 ∧
    label 2 + label 5 = 2 * label 4 := by
  decide +kernel

theorem width (f : I → Int) (low : Int) (h : Preserves f)
    (bounds : ∀ i, low ≤ f i ∧ f i ≤ low + 2) : ∀ i j, f i = f j := by
  have keep : Preserves (fun i => f i - low) := by
    intro i j k l eq
    change f i - low + (f j - low) = f k - low + (f l - low)
    have := h i j k l eq
    omega
  have flat := narrow (fun i => f i - low) keep (by
    intro i
    have := bounds i
    omega)
  intro i j
  have hi := flat i
  have hj := flat j
  omega

end SixData
