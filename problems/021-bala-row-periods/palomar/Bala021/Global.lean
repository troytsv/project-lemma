module

public import Bala021.PrimePower
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

namespace BalaPilot
open Finset

def original (t : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range n, c^(k + t*k.choose 2) * ∏ j ∈ Ico (k+1) n, (c^(t*j) - 1)

theorem cast_original (t : ℕ) (c : ℤ) (n P : ℕ) :
    ((original t c n : ℤ) : ZMod P) = row ((c : ZMod P)^t) c n := by
  simp only [original, row, weight, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub,
    Int.cast_pow, Int.cast_one, ← pow_mul, ← pow_add]

abbrev baseAt (N p : ℕ) (c : ℤ) : ZMod (p ^ N.factorization p) := (c : ZMod _)

noncomputable def discarded (t N : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.sup fun p => localStart t (N.factorization p) (baseAt N p c)

noncomputable def period (t N : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.lcm fun p => localPeriod t (baseAt N p c)

theorem period_pos (t N : ℕ) (c : ℤ) : 0 < period t N c := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact (localPeriod_pos t (baseAt N p c)).ne'

theorem parts {N : ℕ} (hN : 0 < N) (x y : ℤ) :
    x ≡ y [ZMOD (N : ℤ)] ↔ ∀ p ∈ N.primeFactors,
      (x : ZMod (p ^ N.factorization p)) = (y : ZMod (p ^ N.factorization p)) := by
  simp only [Int.modEq_iff_dvd, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd]
  constructor
  · intro h p _
    exact (Nat.ordProj_dvd N p).trans h
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    by_cases hk : k = 0
    · simp [hk]
    have hm : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk).trans hd, hN.ne'⟩
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hN.ne').mp hd)).trans (h p hm)

theorem global_iff (t N : ℕ) (c : ℤ) (m e : ℕ) (ht : 0 < t) (hN : 0 < N) (he : 0 < e) :
    (∀ n, m < n → original t c (n+e) ≡ original t c n [ZMOD (N : ℤ)]) ↔
    discarded t N c ≤ m ∧ period t N c ∣ e := by
  rw [discarded, period, Finset.sup_le_iff, Finset.lcm_dvd_iff]
  have splitAt (p : ℕ) (hp : p ∈ N.primeFactors) :
      (∀ n, m < n → (original t c (n+e) : ZMod (p ^ N.factorization p)) =
        (original t c n : ZMod (p ^ N.factorization p))) ↔
      localStart t (N.factorization p) (baseAt N p c) ≤ m ∧ localPeriod t (baseAt N p c) ∣ e := by
    have ph := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨ph⟩
    have : NeZero (N.factorization p) :=
      ⟨(ph.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'⟩
    simp only [cast_original]
    exact prime_iff (baseAt N p c) ht he
  constructor
  · intro all
    have one (p : ℕ) (hp : p ∈ N.primeFactors) :=
      (splitAt p hp).mp (fun n hn => (parts hN _ _).mp (all n hn) p hp)
    exact ⟨fun p hp => (one p hp).1, fun p hp => (one p hp).2⟩
  · rintro ⟨s,d⟩ n hn
    exact (parts hN _ _).mpr fun p hp => (splitAt p hp).mpr ⟨s p hp,d p hp⟩ n hn

end BalaPilot
