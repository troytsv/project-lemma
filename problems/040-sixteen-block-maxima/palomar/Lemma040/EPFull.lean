module

public import Lemma040.EPShape
public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Family} {w : Mask → Nat}

/-- Count every contained pencil, including in masks larger than four. -/
def rebate (S : Mask) : Nat := (nine.filter fun F => F ⊆ S).card

theorem rebate_pos {S : Mask} (p : ∃ F ∈ nine, F ⊆ S) : 1 ≤ rebate S := by
  obtain ⟨F, f, fs⟩ := p
  unfold rebate
  exact card_pos.mpr ⟨F, mem_filter.mpr ⟨f, fs⟩⟩

theorem nine_subset (sub : eight ⊆ Weighted.fours A) (present : ninth ∈ A) :
    nine ⊆ Weighted.fours A := by
  intro F f
  rcases mem_insert.mp f with rfl | fe
  · exact mem_filter.mpr ⟨present, show ninth.card = 4 by decide +kernel⟩
  · exact sub fe

private theorem nine_count : nine.card = 9 := by decide +kernel

theorem nine_bound (h : Weighted k v A w) (sub : eight ⊆ Weighted.fours A)
    (present : ninth ∈ A) (shape : ∀ S ∈ Weighted.fours A, Shape S)
    (free : ∀ S ∈ Weighted.fours A, Free S) :
    Weighted.fourWeight A w ≤ 9*((4*k-v)/3) ∧
    (∑ S ∈ A, rebate S * w S) ≤ 9*((4*k-v)/3) := by
  have all := nine_subset sub present
  have cap : (∑ S ∈ A, rebate S * w S) ≤ 9*((4*k-v)/3) := by
    calc
      _ = ∑ S ∈ A, ∑ F ∈ nine, if F ⊆ S then w S else 0 := by
        refine sum_congr rfl fun S _ => ?_
        unfold rebate
        rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      _ = ∑ F ∈ nine, Weighted.supersetWeight A w F := by
        rw [sum_comm]
        simp only [Weighted.supersetWeight, sum_filter]
      _ ≤ ∑ _F ∈ nine, (4*k-v)/3 := by
        refine sum_le_sum fun F f => ?_
        have ff : F ∈ A ∧ F.card = 4 := mem_filter.mp (all f)
        exact h.supersets_le ff.1 ff.2
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, nine_count]
  refine ⟨le_trans ?_ cap, cap⟩
  rw [Weighted.fourWeight, Weighted.fours, sum_filter]
  refine sum_le_sum fun S s => ?_
  by_cases size : S.card = 4
  · rw [ite_eq_left size]
    have sf : S ∈ Weighted.fours A := mem_filter.mpr ⟨s, size⟩
    have pencil : S ∈ nine := (shape S sf).full size (free S sf) (h.meet S s ninth present)
    have pos := rebate_pos (S := S) ⟨S, pencil, Subset.rfl⟩
    simpa only [one_mul] using Nat.mul_le_mul_right (w S) pos
  · rw [ite_eq_right size]
    exact Nat.zero_le _

end Capacity16.Pencil8
