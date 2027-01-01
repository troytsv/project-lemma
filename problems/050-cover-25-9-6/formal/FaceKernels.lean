import CoverFaces
import JohnsonSquares

/- Pull the positive form on a level back to indexed sets of the same size.
   The IDs need neither an order nor a decidable equality. In particular two
   different IDs may denote the same set. -/
set_option autoImplicit false
namespace FaceKernels

open Finset CoverFaces JohnsonSquares
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {S : Finset α} {r d a : ℕ} {K : ℕ → ℤ}

section Indexed

variable (I : Finset ι) (A : ι → Finset α) (w : ι → ℤ)

/-- On the common level, containment in a family member is equality.
    Summing the weights at each image preserves the contributions of all its IDs. -/
theorem onLevel (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, (A i).card = r)
    (f : Finset α → ℤ) :
    (∑ U ∈ S.powersetCard r, mass I A w U * f U) = ∑ i ∈ I, w i * f (A i) := by
  unfold mass
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have here : A i ∈ S.powersetCard r := mem_powersetCard.mpr ⟨fit i hi, size i hi⟩
  rw [sum_eq_single_of_mem (A i) here]
  · rw [ite_eq_left (show A i ⊆ A i from fun _ h => h)]
  · intro U hU ne
    have bad : ¬ U ⊆ A i := by
      intro sub
      exact ne (eq_of_subset_of_card_le sub (le_of_eq ((size i hi).trans
        (mem_powersetCard.mp hU).2.symm)))
    rw [ite_eq_right bad, zero_mul]

/-- The two positions in the sum are independently indexed, including i = b.
    The function on the full level is the total signed weight at each set. -/
theorem pullback (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, (A i).card = r)
    (c : ℕ → ℤ) :
    (∑ U ∈ S.powersetCard r, mass I A w U *
      response (S.powersetCard r) c (mass I A w) U) =
      ∑ i ∈ I, ∑ b ∈ I, c (A i ∩ A b).card * (w i * w b) := by
  rw [onLevel I A w fit size (response (S.powersetCard r) c (mass I A w))]
  apply sum_congr rfl
  intro i _
  have inside : response (S.powersetCard r) c (mass I A w) (A i) =
      ∑ b ∈ I, w b * c (A i ∩ A b).card := by
    calc
      _ = ∑ V ∈ S.powersetCard r, mass I A w V * c (A i ∩ V).card :=
        sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := onLevel I A w fit size (fun V => c (A i ∩ V).card)
  rw [inside, mul_sum]
  apply sum_congr rfl
  intro b _
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

/-- A finite ground set of the stated size suffices. The ambient type may be infinite. -/
theorem indexed (ground : S.card = d + d + 1 + a) (bal : Balanced d a K)
    (diag : 0 < K (d + 1)) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, (A i).card = d + 1) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, K (A i ∩ A b).card * (w i * w b) := by
  rw [← pullback I A w fit size K]
  exact JohnsonSquares.nonnegative ground bal diag (mass I A w)

end Indexed

/-- Intersection coefficients on four-subsets of twenty labels. -/
def coeff20 : ℕ → ℤ
  | 0 => 12
  | 1 => -39
  | 2 => 182
  | 3 => -1365
  | 4 => 21840
  | _ => 0

/-- Intersection coefficients on seven-subsets of twenty-two labels. -/
def coeff22 : ℕ → ℤ
  | 0 => -7
  | 1 => 9
  | 2 => -15
  | 3 => 33
  | 4 => -99
  | 5 => 429
  | 6 => -3003
  | 7 => 45045
  | _ => 0

theorem balanced20 : Balanced 3 13 coeff20 := by
  intro i hi
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> decide

theorem balanced22 : Balanced 6 9 coeff22 := by
  intro i hi
  have cases7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem positive20 (ground : S.card = 20) (H : Finset α → ℤ) :
    0 ≤ ∑ U ∈ S.powersetCard 4, H U *
      (∑ V ∈ S.powersetCard 4, coeff20 (U ∩ V).card * H V) :=
  JohnsonSquares.nonnegative (S := S) (d := 3) (a := 13) ground balanced20 (by decide) H

theorem positive22 (ground : S.card = 22) (H : Finset α → ℤ) :
    0 ≤ ∑ U ∈ S.powersetCard 7, H U *
      (∑ V ∈ S.powersetCard 7, coeff22 (U ∩ V).card * H V) :=
  JohnsonSquares.nonnegative (S := S) (d := 6) (a := 9) ground balanced22 (by decide) H

theorem indexed20 (I : Finset ι) (A : ι → Finset α) (w : ι → ℤ)
    (ground : S.card = 20) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, (A i).card = 4) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, coeff20 (A i ∩ A b).card * (w i * w b) :=
  indexed I A w (S := S) (d := 3) (a := 13) ground balanced20 (by decide) fit size

theorem indexed22 (I : Finset ι) (A : ι → Finset α) (w : ι → ℤ)
    (ground : S.card = 22) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, (A i).card = 7) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, coeff22 (A i ∩ A b).card * (w i * w b) :=
  indexed I A w (S := S) (d := 6) (a := 9) ground balanced22 (by decide) fit size

/-- The normalizations can be checked even with two unrelated weight arrays. -/
theorem certificate20 (ground : S.card = 20) (H J : Finset α → ℤ) :
    let L := S.powersetCard 4
    371280 * (∑ U ∈ L, H U * response L coeff20 J U) =
      13 * ∑ U ∈ L, response L coeff20 H U * response L coeff20 J U := by
  have scale : ((13 : ℤ) + (3 + 1 : ℕ)) * coeff20 (3 + 1) = 371280 := by decide
  dsimp only
  rw [← scale]
  exact JohnsonSquares.pairing (S := S) (d := 3) (a := 13) ground balanced20 H J

theorem certificate22 (ground : S.card = 22) (H J : Finset α → ℤ) :
    let L := S.powersetCard 7
    720720 * (∑ U ∈ L, H U * response L coeff22 J U) =
      9 * ∑ U ∈ L, response L coeff22 H U * response L coeff22 J U := by
  have scale : ((9 : ℤ) + (6 + 1 : ℕ)) * coeff22 (6 + 1) = 720720 := by decide
  dsimp only
  rw [← scale]
  exact JohnsonSquares.pairing (S := S) (d := 6) (a := 9) ground balanced22 H J

end FaceKernels
