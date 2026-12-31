import TTMaps
import Mathlib.Data.Int.Basic

/-! Both reductions use the same integer vector and the same set of positions. -/

namespace TwoTests

open Finset

universe u

section Coordinates

variable {J : Type*}

private def reduceAt (m : J → ℕ) : (J → ℤ) →+ ((j : J) → ZMod (m j)) where
  toFun z j := (z j : ZMod (m j))
  map_zero' := by
    funext j
    exact Int.cast_zero
  map_add' x y := by
    funext j
    exact Int.cast_add (x j) (y j)

private theorem reduce_onto (m : J → ℕ) : Function.Surjective (reduceAt m) := by
  intro y
  refine ⟨fun j => Classical.choose (ZMod.intCast_surjective (y j)), ?_⟩
  funext j
  exact Classical.choose_spec (ZMod.intCast_surjective (y j))

private theorem reduce_zero (m : J → ℕ) (z : J → ℤ) :
    reduceAt m z = 0 ↔ ∀ j, (m j : ℤ) ∣ z j := by
  rw [funext_iff]
  exact forall_congr' fun j => ZMod.intCast_zmod_eq_zero_iff_dvd (z j) (m j)

private theorem reduce_ne (m : J → ℕ) (z : J → ℤ) :
    reduceAt m z ≠ 0 ↔ ∃ j, ¬ (m j : ℤ) ∣ z j := by
  rw [ne_eq, reduce_zero, not_forall]

/-- To recover the extra digit, first test a multiple of the second
modulus, then its quotient by p. No relation between the moduli is assumed. -/
private theorem integral_test (p : ℕ) (hp : p.Prime) (a q : J → ℕ) :
    (∀ z : J → ℤ, p • reduceAt q z = 0 → reduceAt (fun j => p ^ a j) z = 0) ↔
    ∀ j, 0 < a j → p * p ^ a j ∣ q j := by
  classical
  constructor
  · intro hk j hj
    have step (c : ℕ) (hd : q j ∣ p * c) : p ^ a j ∣ c := by
      let z : J → ℤ := fun k => if j = k then (c : ℤ) else 0
      have hb : p • reduceAt q z = 0 := by
        funext k
        change p • (z k : ZMod (q k)) = 0
        by_cases he : j = k
        · subst k
          dsimp only [z]
          rw [ite_eq_left rfl, Int.cast_natCast, nsmul_eq_mul, ← Nat.cast_mul,
            ZMod.natCast_eq_zero_iff]
          exact hd
        · dsimp only [z]
          rw [ite_eq_right he, Int.cast_zero, smul_zero]
      have ha := (reduce_zero _ z).mp (hk z hb) j
      change ((p ^ a j : ℕ) : ℤ) ∣ z j at ha
      dsimp only [z] at ha
      rwa [ite_eq_left rfl, Int.natCast_dvd_natCast] at ha
    have hd := step (q j) (dvd_mul_left _ _)
    obtain ⟨c, hc⟩ := (dvd_pow_self p hj.ne').trans hd
    have hc' := step c (dvd_of_eq hc)
    rw [hc]
    exact mul_dvd_mul_left p hc'
  · intro hr z hz
    apply (reduce_zero _ z).mpr
    intro j
    by_cases hj : 0 < a j
    · have he := congrFun hz j
      change p • (z j : ZMod (q j)) = 0 at he
      rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at he
      have h := (Int.natCast_dvd_natCast.mpr (hr j hj)).trans he
      have hp0 : (p : ℤ) ≠ 0 := by
        have := hp.pos
        omega
      rwa [Nat.cast_mul, mul_dvd_mul_iff_left hp0] at h
    · simp [Nat.eq_zero_of_not_pos hj]

end Coordinates

/-- Coordinatewise integer reductions with arbitrary positive second moduli. -/
theorem second_moduli :
  ∀ {J : Type u} [Fintype J] (p : ℕ), p.Prime →
    ∀ (a q : J → ℕ) (N : ℕ), (∀ j, 0 < q j) →
      ((∀ x : Fin N → J → ℤ,
        (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
          (∃ j, ¬ ((q j : ℤ) ∣ ∑ i ∈ S, x i j))) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
       ∀ j, 0 < a j → p * p ^ a j ∣ q j) := by
  intro J instJ p hp a q N _hq
  have result := two_maps p hp a N (reduceAt (fun j => p ^ a j)) (reduceAt q) (reduce_onto _)
  rw [integral_test p hp a q] at result
  simpa only [reduce_ne, reduce_zero, Finset.sum_apply] using result

/-- The original square test, allowing a different p-power in each coordinate. -/
theorem mixed_squares :
  ∀ {J : Type u} [Fintype J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ),
      ((∀ x : Fin N → J → ℤ,
        (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
          (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j))) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N) := by
  intro J instJ p hp a N
  have result := second_moduli p hp a (fun j => (p ^ a j) ^ 2) N
    (fun j => pow_pos (pow_pos hp.pos _) _)
  have hd : ∀ j, 0 < a j → p * p ^ a j ∣ (p ^ a j) ^ 2 := by
    intro j hj
    rw [pow_two]
    exact mul_dvd_mul_right (dvd_pow_self p hj.ne') _
  rw [and_iff_left hd] at result
  simpa only [Nat.cast_pow] using result

end TwoTests
