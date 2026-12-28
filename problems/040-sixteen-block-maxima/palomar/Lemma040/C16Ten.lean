module

public import Lemma040.C16Board
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Capacity16
set_option autoImplicit false
open Finset

/-- Each point needs five blocks to meet its nine partners, but only
    forty-eight point-block incidences are available. -/
theorem no_ten (B : Board 10) : ¬ Cover 3 B := by
  intro h
  let blocks (x : Fin 10) := univ.filter (fun j : Fin 16 => x ∈ B j)
  have degree (x : Fin 10) : 5 ≤ (blocks x).card := by
    have partners : univ.erase x ⊆ (blocks x).biUnion (fun j => (B j).erase x) := by
      intro y hy
      have hyx := (mem_erase.mp hy).1
      obtain ⟨j, hx, hy'⟩ := h.2 x y hyx.symm
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hx⟩, mem_erase.mpr ⟨hyx, hy'⟩⟩
    have two : ∀ j ∈ blocks x, ((B j).erase x).card ≤ 2 := by
      intro j hj
      rw [card_erase_of_mem (mem_filter.mp hj).2]
      exact Nat.sub_le_sub_right (h.1 j) 1
    have nine := (card_le_card partners).trans
      (card_biUnion_le_card_mul (blocks x) (fun j => (B j).erase x) 2 two)
    rw [card_erase_of_mem (mem_univ x), card_fin] at nine
    omega
  have count : (∑ x : Fin 10, (blocks x).card) = ∑ j : Fin 16, (B j).card := by
    calc
      _ = ∑ j : Fin 16, (univ.filter (fun x : Fin 10 => x ∈ B j)).card := by
        simp only [blocks, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ = _ := by simp only [filter_mem_eq_inter, univ_inter]
  have lo := card_nsmul_le_sum univ (fun x => (blocks x).card) 5 (fun x _ => degree x)
  have hi := sum_le_card_nsmul univ (fun j => (B j).card) 3 (fun j _ => h.1 j)
  have bad := (lo.trans_eq count).trans hi
  rw [card_fin, card_fin] at bad
  exact (by decide : ¬ (10 : Nat) • (5 : Nat) ≤ (16 : Nat) • (3 : Nat)) bad

end Capacity16
