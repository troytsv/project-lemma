import SteinerCases

/-!
A nonconsecutive example. Its finite checks use only the thirteen
translations of a named four-set, individually and in pairs.
-/

namespace SimpleLeave.ThirteenLabels

open Finset

def points := Finset.range 13
def line (i : ℕ) : Finset ℕ := {i, (i + 1) % 13, (i + 3) % 13, (i + 9) % 13}
def plane := points.image line
def dozen := plane.erase (line 0)

private theorem shape : ∀ i ∈ points, line i ⊆ points ∧ (line i).card = 4 := by decide

private theorem crossings :
    ∀ i ∈ points, ∀ j ∈ points, i ≠ j → (line i ∩ line j).card < 2 := by decide

theorem admissible : ∀ i : ℕ, i < 2 →
    (4 - i).choose (2 - i) ∣ (points.card - i).choose (2 - i) := by
  intro i hi
  have split_i : i = 0 ∨ i = 1 := by omega
  rcases split_i with rfl | rfl <;> decide

theorem recover_four_set :
    dozen.card = 12 ∧ Retains points 2 4 dozen plane ∧
    plane \ dozen = {{0, 1, 3, 9}} ∧
    ∀ D, Retains points 2 4 dozen D → D = plane := by
  have inj : Set.InjOn line (↑points : Set ℕ) := by
    intro i hi j hj eq
    by_contra ne
    have h := crossings i hi j hj ne
    rw [eq, inter_self, (shape j hj).2] at h
    omega
  have size : plane.card = 13 :=
    (card_image_of_injOn (s := points) inj).trans (card_range 13)
  have zero : line 0 ∈ plane := mem_image_of_mem line (show 0 ∈ points by decide)
  have old : dozen.card = 12 :=
    (card_erase_of_mem zero).trans (congrArg (fun n : ℕ => n - 1) size)
  have valid : plane ⊆ points.powersetCard 4 := by
    intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    exact mem_powersetCard.mpr (shape i hi)
  have meet : ∀ B ∈ plane, ∀ R ∈ plane, B ≠ R → (B ∩ R).card < 2 := by
    intro B hB R hR ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hR
    exact crossings i hi j hj (fun e => ne (congrArg line e))
  have volume : plane.card * (4 : ℕ).choose 2 = points.card.choose 2 := by
    exact (congrArg (fun n : ℕ => n * (4 : ℕ).choose 2) size).trans
      (show 13 * (4 : ℕ).choose 2 = points.card.choose 2 by decide)
  have short : dozen.card + 1 = points.card.choose 2 / (4 : ℕ).choose 2 := by
    exact (congrArg (fun n : ℕ => n + 1) old).trans
      (show 12 + 1 = points.card.choose 2 / (4 : ℕ).choose 2 by decide)
  have sub : dozen ⊆ plane := erase_subset _ _
  have h := identify_fill (k := 4) (by decide) admissible sub valid meet volume short
  have named : line 0 = {0, 1, 3, 9} := by decide
  have restored : plane \ dozen = {line 0} := sdiff_erase_self zero
  rw [named] at restored
  exact ⟨old, h.1, restored, h.2⟩

end SimpleLeave.ThirteenLabels
