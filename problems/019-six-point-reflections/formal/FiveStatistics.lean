import FiveData
import ReflectionCore

open Finset

namespace Reflection019

/-- The gcd of the absolute coordinates of a normalized integer list. -/
def coordinateGCD (b : List ℤ) : ℕ :=
  b.foldl (fun d z => Nat.gcd d z.natAbs) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveCatalogue_length_nodup : fiveCatalogue.length = 144 ∧ fiveCatalogue.Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fiveCatalogue_members_checked :
    fiveCatalogue.all (fun b => decide
      (b.length = 5 ∧ b.Pairwise (· < ·) ∧ b[0]? = some 0 ∧ coordinateGCD b = 1 ∧
        b.toFinset.card = 5 ∧
        (∀ a ∈ b.toFinset, ∀ m ∈ b.toFinset, ∀ c ∈ b.toFinset, a + c = 2 * m → a = m) ∧
        (reflections b.toFinset).card ≤ 21 ∧ ∀ z ∈ b.toFinset, 0 ≤ z ∧ z ≤ 24)) = true := by
  decide +kernel

/-- Every listed shape is a valid primitive five-point example of diameter at most 24. -/
theorem fiveCatalogue_member_spec {b : List ℤ} (hb : b ∈ fiveCatalogue) :
    b.length = 5 ∧ b.Pairwise (· < ·) ∧ b[0]? = some 0 ∧ coordinateGCD b = 1 ∧
      b.toFinset.card = 5 ∧ ProgressionFree b.toFinset ∧
      (reflections b.toFinset).card ≤ 21 ∧ ∀ z ∈ b.toFinset, 0 ≤ z ∧ z ≤ 24 := by
  unfold ProgressionFree
  exact of_decide_eq_true (List.all_eq_true.mp fiveCatalogue_members_checked b hb)

theorem fiveCatalogue_attains_diameter : ∃ b ∈ fiveCatalogue, 0 ∈ b ∧ 24 ∈ b := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveCatalogue_count_by_reflections :
    (fiveCatalogue.filter (fun b => (reflections b.toFinset).card = 19)).length = 2 ∧
    (fiveCatalogue.filter (fun b => (reflections b.toFinset).card = 20)).length = 28 ∧
    (fiveCatalogue.filter (fun b => (reflections b.toFinset).card = 21)).length = 114 := by
  decide +kernel

end Reflection019
