import PPCoset
import PPLower
import Mathlib.Algebra.GroupWithZero.Divisibility

namespace PrimePowerSum

open Finset

variable {r n N : ℕ}

private def residues (n : ℕ) (a : Fin N → Fin r → ℤ) : Fin N → Vec r n :=
  fun i j => (a i j : ZMod n)

private theorem zero_iff (n : ℕ) (a : Fin N → Fin r → ℤ) (s : Finset (Fin N)) :
    (∑ i ∈ s, residues n a i) = 0 ↔ ∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j := by
  rw [funext_iff]
  -- Pointwise casting commutes with the sum over the chosen positions.
  simp only [residues, Finset.sum_apply, Pi.zero_apply, ← Int.cast_sum,
             ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem lift_nonzero (hn : 0 < n) (a : Fin N → Fin r → ℤ)
    (hadm : ∀ i, ∃ j, ¬ ((n : ℤ) ∣ a i j)) (i : Fin N) :
    n • residues (n ^ 2) a i ≠ 0 := by
  obtain ⟨j, hj⟩ := hadm i
  intro h
  have hc := congrFun h j
  change n • (a i j : ZMod (n ^ 2)) = 0 at hc
  have hn0 : (n : ℤ) ≠ 0 := by omega
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow, pow_two, mul_dvd_mul_iff_left hn0] at hc
  exact hj hc

theorem above {p e : ℕ} [Fact p.Prime] (hn : n = p ^ e)
    (hr : 0 < r) (hN : 2 * (r * (n - 1)) < N) : Forces r n N := by
  intro a hadm
  have hp : 0 < n := by rw [hn]; exact pow_pos (Fact.out : p.Prime).pos e
  have ho := prime_power_coset hn hr (residues n a) (by rwa [Fintype.card_fin])
  obtain ⟨s, hne, hb, hg⟩ := of_opposite (residues n a) (residues (n ^ 2) a)
    ho (fun i => nsmul_vec _) (lift_nonzero hp a hadm)
  refine ⟨s, hne, (zero_iff n a s).mp hb, ?_⟩
  by_contra hnex
  apply hg
  apply (zero_iff (n ^ 2) a s).mpr
  intro j
  rw [Nat.cast_pow]
  by_contra h
  exact hnex ⟨j, h⟩

/-- A coordinate sum is nonzero modulo the square, with no restriction on the
length of the nonempty selection. Every length below the threshold fails. -/
theorem prime_power_iff (p e r N : ℕ) (hp : p.Prime) (he : 0 < e) (hr : 0 < r) :
    Forces r (p ^ e) N ↔ 2 * r * (p ^ e - 1) + 1 ≤ N := by
  let : Fact p.Prime := ⟨hp⟩
  rw [mul_assoc]
  constructor
  · intro h
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hl =>
      below (Nat.one_lt_pow he.ne' hp.one_lt) hl h))
  · intro h
    exact above (p := p) (e := e) rfl hr (Nat.lt_of_succ_le h)

/-- The least positive length in Question 3.1 for every prime power. -/
theorem prime_power_least (p e r : ℕ) (hp : p.Prime) (he : 0 < e) (hr : 0 < r) :
    IsLeast {N : ℕ | 0 < N ∧ Forces r (p ^ e) N} (2 * r * (p ^ e - 1) + 1) := by
  refine ⟨⟨Nat.succ_pos _, (prime_power_iff p e r _ hp he hr).mpr le_rfl⟩, ?_⟩
  intro N hN
  exact (prime_power_iff p e r N hp he hr).mp hN.2

end PrimePowerSum
