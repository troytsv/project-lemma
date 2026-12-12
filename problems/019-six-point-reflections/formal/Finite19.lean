import Numeric

namespace Prime019

/-- Normalized equality cases and the scalars taking the first case to each of them. -/
def shapes19 : List (ℕ × List ℕ) :=
  [(1, [0,1,3,12,14,15]), (13, [0,1,4,5,11,13]), (14, [0,1,4,6,14,16]),
   (8, [0,1,5,6,8,17]), (15, [0,1,7,9,15,16])]

def verifyTail19 (ys : List ℕ) : Bool :=
  let xs := 0 :: 1 :: ys
  if badAP 19 xs then true else
    (valueCount 19 xs == 18) && shapes19.any (fun item => item.2 == xs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked19 : (tails 19 4 2).all verifyTail19 = true := by decide +kernel

theorem normalized19 {ys : List ℕ} (hm : ys ∈ tails 19 4 2)
    (hAP : badAP 19 (0 :: 1 :: ys) = false) :
    valueCount 19 (0 :: 1 :: ys) = 18 ∧ ∃ d, (d, 0 :: 1 :: ys) ∈ shapes19 := by
  have h := List.all_eq_true.mp checked19 ys hm
  simp only [verifyTail19, hAP, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    List.any_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  obtain ⟨⟨d, xs⟩, hmem, rfl⟩ := h.2
  exact ⟨d, hmem⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_inventory19 : (tails 19 4 2).length = 2380 ∧
    ((tails 19 4 2).filter (fun ys => !(badAP 19 (0 :: 1 :: ys)))).length = 5 := by
  decide +kernel

end Prime019
