module

public import Lemma039.LatinRepairLoad

@[expose] public section

namespace LatinBridge

/-- The least fourth-root ceiling meets both repair budgets, including at
perfect fourth powers. The lower threshold is fixed before choosing n. -/
theorem fourth_scale {n M q : ℕ} (hn : M^4 < n) (hM : 64 * (262144*q^2) ≤ M) :
    ∃ s : ℕ, M < s ∧ 0 < s ∧ (s-1)^4 < n ∧ n ≤ s^4 ∧ s^4 ≤ 16*n ∧
      4*LatinGrid.width q s ≤ n ∧ n ≤ 2^(6*s-1) := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hex : ∃ r : ℕ, n ≤ r^4 := by
    refine ⟨n, ?_⟩
    simpa only [pow_one] using Nat.pow_le_pow_right hn0 (show 1 ≤ 4 by decide)
  let s := Nat.find hex
  have hn4 : n ≤ s^4 := Nat.find_spec hex
  have hMs : M < s := by
    by_contra! h
    exact (not_le_of_gt hn) (hn4.trans (Nat.pow_le_pow_left h 4))
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hMs
  have hl : (s-1)^4 < n := by
    by_contra! h
    have hle : s ≤ s-1 := Nat.find_min' hex h
    omega
  have hu : s^4 ≤ 16*n := by
    by_cases hh : s = 1
    · rw [hh, one_pow]
      omega
    calc
      s^4 ≤ (2*(s-1))^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16 * (s-1)^4 := by rw [mul_pow]; rfl
      _ ≤ 16*n := Nat.mul_le_mul_left _ hl.le
  have hw : 16 * (4 * LatinGrid.width q s) ≤ 16*n := by
    calc
      _ = 64 * (262144*q^2) * s := by unfold LatinGrid.width; ring
      _ ≤ s*s := Nat.mul_le_mul_right _ (hM.trans hMs.le)
      _ = s^2 := (pow_two s).symm
      _ ≤ s^4 := Nat.pow_le_pow_right hs (by decide)
      _ ≤ 16*n := hu
  exact ⟨s,hMs,hs,hl,hn4,hu,by omega,LatinRepair.power_budget hs hn4⟩

end LatinBridge
