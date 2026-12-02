import BisectionMoments

namespace Design16.Bisection
open Finset

def pairPrice (j : ℕ) : ℤ :=
  668 - 308 * (j : ℤ) + 68 * (j.choose 2 : ℤ) - 12 * (j.choose 3 : ℤ)

theorem heptad_moment_excluding_self (D : Family) (hd : Design D)
    {B : Points} (hB : B ∈ D) (t : ℕ) (ht : t ≤ 3) :
    (∑ C ∈ D.erase B, (C ∩ B).card.choose t) + (7 : ℕ).choose t =
      (7 : ℕ).choose t * multiplicity t := by
  classical
  have m := moment_sum D B t (multiplicity t) (fun Q hQ => by
    simpa [through, hQ] using lower D hd Q (by omega))
  have rem := D.sum_erase_add (fun C => (C ∩ B).card.choose t) hB
  simpa [hd.1 B hB] using rem.trans m

theorem fixed_heptad_price (D : Family) (hd : Design D) {B : Points} (hB : B ∈ D) :
    ∑ C ∈ D.erase B, pairPrice (C ∩ B).card = -3648 := by
  classical
  have h0 := heptad_moment_excluding_self D hd hB 0 (by decide)
  have h1 := heptad_moment_excluding_self D hd hB 1 (by decide)
  have h2 := heptad_moment_excluding_self D hd hB 2 (by decide)
  have h3 := heptad_moment_excluding_self D hd hB 3 (by decide)
  norm_num [multiplicity, Nat.choose] at h0 h1 h2 h3
  simp only [pairPrice, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  simp only [← Nat.cast_sum]
  omega

theorem ordered_heptad_prices (D : Family) (hd : Design D) :
    (∑ B ∈ D, ∑ C ∈ D.erase B, pairPrice (C ∩ B).card) = -291840 := by
  have size := lower D hd ∅ (by simp)
  have h80 : D.card = 80 := by simpa [through, multiplicity] using size
  rw [sum_congr rfl fun B hB => fixed_heptad_price D hd hB]
  simp [h80]

#print axioms ordered_heptad_prices
end Design16.Bisection
