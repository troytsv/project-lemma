module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7.Pay
set_option autoImplicit false

theorem arithmetic {k v d s t : Nat} (pos : 0 < k)
    (paid : d*v ≤ s*k + t*((4*k-v)/3))
    (ceiling : 21*s + 4*t ≤ 72*d) (strict : 21*s < 72*d)
    (special : 40*s + 7*t < 137*d) :
    7*v ≤ 24*k ∧ (7*v = 24*k → 21 ∣ k) ∧ ¬ (v = 137 ∧ k = 40) := by
  have no40 : ¬ (v = 137 ∧ k = 40) := by
    rintro ⟨rfl, rfl⟩
    change d*137 ≤ s*40 + t*7 at paid
    rw [Nat.mul_comm d 137, Nat.mul_comm s 40, Nat.mul_comm t 7] at paid
    exact (not_le_of_gt special) paid
  by_cases high : 24*k ≤ 7*v
  · let a := (4*k-v)/3
    change d*v ≤ s*k + t*a at paid
    have fit : 21*a ≤ 4*k := by unfold a; omega
    have charge := Nat.mul_le_mul_left t fit
    rw [Nat.mul_left_comm t 21 a, Nat.mul_left_comm t 4 k] at charge
    have cap := Nat.mul_le_mul_right k ceiling
    rw [Nat.add_mul, Nat.mul_assoc 21 s k, Nat.mul_assoc 4 t k, Nat.mul_assoc 72 d k] at cap
    have bound : 7*v ≤ 24*k := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < d by omega)
      rw [Nat.mul_left_comm d 7 v, Nat.mul_left_comm d 24 k]
      omega
    have lower := Nat.mul_le_mul_left d high
    rw [Nat.mul_left_comm d 24 k, Nat.mul_left_comm d 7 v] at lower
    have positive : 0 < t := by
      have slack := Nat.mul_lt_mul_of_pos_right strict pos
      rw [Nat.mul_assoc 21 s k, Nat.mul_assoc 72 d k] at slack
      by_contra h
      rw [show t = 0 by omega, Nat.zero_mul] at paid
      omega
    have tight : 4*k ≤ 21*a := by
      refine Nat.le_of_mul_le_mul_left ?_ positive
      rw [Nat.mul_left_comm t 4 k, Nat.mul_left_comm t 21 a]
      omega
    exact ⟨bound, fun _ => ⟨k - 5*a, by omega⟩, no40⟩
  · exact ⟨by omega, fun h => False.elim (high h.ge), no40⟩

end Capacity16.Pencil7.Pay
