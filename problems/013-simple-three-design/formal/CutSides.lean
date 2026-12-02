import CutTotals
import CutKernel
import CutLocal
import CutAdjacency

namespace Design16.GoodCuts
open Finset Bisection

abbrev sides := (univ : Points).powersetCard 8
abbrev Good (D : Family) (S : Points) :=
  hist D S 0 + hist D S 7 = 0 ∧ hist D S 1 ≤ 1 ∧ hist D S 6 ≤ 1

def rooted (D : Family) : Family := sides.filter (fun S => Good D S ∧ (0 : Fin 16) ∈ S)

theorem flip_side (S : Points) (h : S ∈ sides) : Sᶜ ∈ sides := by
  apply mem_powersetCard.mpr
  exact ⟨subset_univ _, by simp [card_compl, (mem_powersetCard.mp h).2]⟩

theorem hist_flip (D : Family) (hd : Design D) (S : Points) (i : ℕ) (hi : i ≤ 7) :
    hist D Sᶜ i = hist D S (7-i) := by
  unfold hist
  congr 1
  ext B
  simp only [mem_filter]
  by_cases hb : B ∈ D
  · have e := card_inter_add_card_sdiff B S
    rw [sdiff_eq_inter_compl, hd.1 B hb] at e
    simp only [hb, true_and]
    omega
  · simp [hb]

theorem good_flip (D : Family) (hd : Design D) (S : Points) : Good D Sᶜ ↔ Good D S := by
  unfold Good

  simp only [hist_flip D hd S 0 (by decide), hist_flip D hd S 1 (by decide), hist_flip D hd S 6 (by decide), hist_flip D hd S 7 (by decide)]
  norm_num only [Nat.reduceSub]
  omega

theorem sum_flip (f : Points → ℤ) : (∑ S ∈ sides, f Sᶜ) = ∑ S ∈ sides, f S := by
  exact sum_nbij' (fun s : Points => sᶜ) (fun s : Points => sᶜ) flip_side flip_side
    (by simp) (by simp) (by simp)

def weight (D : Family) (S : Points) : ℤ :=
  CutLocal.orientedWeight (hist D S 0) (hist D S 1) (hist D S 3) (hist D S 6) (hist D S 7)

def price (D : Family) (S : Points) : ℤ :=
  CutLocal.score (hist D S 0) (hist D S 1) (hist D S 3) (hist D S 4) (hist D S 6) (hist D S 7)

theorem price_split (D : Family) (hd : Design D) (S : Points) :
    price D S = 16 + 300*((hist D S 0 : ℤ) + hist D S 7)
      - 8*((hist D S 1 : ℤ) + hist D S 6) + weight D S + weight D Sᶜ := by
  unfold price CutLocal.score weight
  simp only [hist_flip D hd S 0 (by decide), hist_flip D hd S 1 (by decide), hist_flip D hd S 3 (by decide), hist_flip D hd S 6 (by decide), hist_flip D hd S 7 (by decide)]


theorem pair_total (D : Family) (hd : Design D) :
    (∑ S ∈ sides, ∑ B ∈ D, ∑ C ∈ D.erase B,
      CutKernel.orientedWeight (S ∩ B).card (S ∩ C).card) = -291840 := by
  calc
    _ = ∑ B ∈ D, ∑ C ∈ D.erase B, CutKernel.pairKernel B C := by
      rw [sum_comm]
      apply sum_congr rfl
      intro B _
      exact sum_comm
    _ = ∑ B ∈ D, ∑ C ∈ D.erase B, pairPrice (C ∩ B).card := by
      apply sum_congr rfl
      intro B hb
      apply sum_congr rfl
      intro C hc
      rw [CutKernel.pairKernel_eq B C (hd.1 B hb) (hd.1 C (mem_of_mem_erase hc))
        (ne_of_mem_erase hc).symm, inter_comm B C]
      rfl
    _ = _ := ordered_heptad_prices D hd

theorem total_of_parts (D : Family) (hd : Design D)
    (h0 : (∑ S ∈ sides, (hist D S 0 : ℤ)) = 720)
    (h1 : (∑ S ∈ sides, (hist D S 1 : ℤ)) = 20160)
    (h6 : (∑ S ∈ sides, (hist D S 6 : ℤ)) = 20160)
    (h7 : (∑ S ∈ sides, (hist D S 7 : ℤ)) = 720)
    (hw : ∀ S ∈ sides, (∑ B ∈ D, ∑ C ∈ D.erase B,
      CutKernel.orientedWeight (S ∩ B).card (S ∩ C).card) = 2 * weight D S) :
    (∑ S ∈ sides, price D S) = 23520 := by
  have hp := pair_total D hd
  rw [sum_congr rfl hw, ← mul_sum] at hp
  rw [sum_congr rfl (fun S _ => price_split D hd S)]
  simp only [sum_add_distrib, sum_sub_distrib, mul_add, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [sum_flip, h0, h1, h6, h7]
  have c : sides.card = 12870 := by rw [card_powersetCard]; decide
  rw [c]
  rw [add_assoc, ← two_mul (∑ S ∈ sides, weight D S), hp]
  decide

theorem many_of_total (D : Family) (hd : Design D)
    (hprice : (∑ S ∈ sides, price D S) = 23520) : 735 ≤ (rooted D).card := by
  classical
  have estimate := sum_le_sum (s := sides) (f := price D)
    (g := fun S => if Good D S then (16:ℤ) else 0)
    (fun S hs => CutLocal.physical_local_score D hd S (mem_powersetCard.mp hs).2)
  rw [hprice, ← sum_filter] at estimate
  let goods := sides.filter (Good D)
  have many : 1470 ≤ goods.card := by
    change _ ≤ ∑ _ ∈ goods, (16:ℤ) at estimate
    rw [sum_const, nsmul_eq_mul] at estimate
    omega
  have flip (S : Points) : S ∈ goods → Sᶜ ∈ goods := fun h =>
    mem_filter.mpr ⟨flip_side S (mem_filter.mp h).1, (good_flip D hd S).mpr (mem_filter.mp h).2⟩
  let left := goods.filter (fun S => (0 : Fin 16) ∈ S)
  let right := goods.filter (fun S => (0 : Fin 16) ∉ S)
  have bij : left.card = right.card := by
    apply card_nbij' (fun S : Points => Sᶜ) (fun S : Points => Sᶜ)
    · intro S h
      exact mem_filter.mpr ⟨flip S (mem_filter.mp h).1, by simpa using (mem_filter.mp h).2⟩
    · intro S h
      exact mem_filter.mpr ⟨flip S (mem_filter.mp h).1, mem_compl.mpr (mem_filter.mp h).2⟩
    · intro S _; exact compl_compl S
    · intro S _; exact compl_compl S
  have total : left.card + right.card = goods.card := card_filter_add_card_filter_not (fun S => (0 : Fin 16) ∈ S)
  have eq : rooted D = left := by ext S; simp [rooted, left, goods, and_assoc]
  rw [eq]
  omega

theorem adjacent_of_many (D : Family) (many : 735 ≤ (rooted D).card) :
    ∃ S ∈ rooted D, ∃ T ∈ rooted D, S ≠ T ∧ ((S ∩ T).card = 7 ∨ (S ∩ Tᶜ).card = 7) := by
  apply CutAdjacency.adjacent_bisections _ _ _ many
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  · exact fun _ h => (mem_filter.mp h).2.2

end Design16.GoodCuts
