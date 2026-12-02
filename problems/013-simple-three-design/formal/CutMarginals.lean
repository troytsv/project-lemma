import CutKernel
import BisectionMoments

namespace Design16.CutMarginals
open Finset
open Design16.Bisection (Points Family Design through hist)

def sides : Finset Points := (univ : Points).powersetCard 8

def fixedCount (B : Points) (i : ℕ) :=
  (sides.filter fun S => (B ∩ S).card = i).card

theorem fixedCount_choose (B : Points) (hB : B.card = 7) (i : ℕ) (hi : i ≤ 8) :
    fixedCount B i = (7 : ℕ).choose i * (9 : ℕ).choose (8 - i) := by
  have hBc : Bᶜ.card = 9 := by simp [card_compl, hB]
  have hF : (sides.filter fun S => (B ∩ S).card = i) =
      (univ : Points).powerset.filter (fun S =>
        (S ∩ (Bᶜ ∩ Bᶜ)).card = 8 - i ∧ (S ∩ (Bᶜ ∩ B)).card = 0 ∧
        (S ∩ (B ∩ Bᶜ)).card = 0 ∧ (S ∩ (B ∩ B)).card = i) := by
    ext S
    have hsplit : (S ∩ B).card + (S ∩ Bᶜ).card = S.card := by
      have he : S ∩ Bᶜ = S \ B := by
        ext x
        simp
      rw [he]
      exact card_inter_add_card_sdiff S B
    simp [sides, inter_comm B S]
    omega
  unfold fixedCount
  rw [hF, Design16.CutKernel.four_cell_count]
  simp [hB, hBc, Nat.mul_comm]

theorem fixedCount_four (B : Points) (hB : B.card = 7) :
    fixedCount B 0 = 9 ∧ fixedCount B 1 = 252 ∧
    fixedCount B 6 = 252 ∧ fixedCount B 7 = 9 := by
  rw [fixedCount_choose B hB 0 (by decide), fixedCount_choose B hB 1 (by decide),
    fixedCount_choose B hB 6 (by decide), fixedCount_choose B hB 7 (by decide)]
  decide

theorem sum_hist_choose (D : Family) (hsz : ∀ B ∈ D, B.card = 7) (i : ℕ) (hi : i ≤ 8) :
    (∑ S ∈ sides, hist D S i) = D.card * ((7 : ℕ).choose i * (9 : ℕ).choose (8 - i)) := by
  calc
    _ = ∑ B ∈ D, fixedCount B i := by
      simp only [hist, fixedCount, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := by
      rw [sum_congr rfl (fun B hB => fixedCount_choose B (hsz B hB) i hi)]
      simp

theorem sum_hist_four (D : Family) (hsz : ∀ B ∈ D, B.card = 7) (hD : D.card = 80) :
    (∑ S ∈ sides, hist D S 0) = 720 ∧ (∑ S ∈ sides, hist D S 1) = 20160 ∧
    (∑ S ∈ sides, hist D S 6) = 20160 ∧ (∑ S ∈ sides, hist D S 7) = 720 := by
  rw [sum_hist_choose D hsz 0 (by decide), sum_hist_choose D hsz 1 (by decide),
    sum_hist_choose D hsz 6 (by decide), sum_hist_choose D hsz 7 (by decide), hD]
  decide

theorem design_sum_hist_four (D : Family) (hD : Design D) :
    (∑ S ∈ sides, hist D S 0) = 720 ∧ (∑ S ∈ sides, hist D S 1) = 20160 ∧
    (∑ S ∈ sides, hist D S 6) = 20160 ∧ (∑ S ∈ sides, hist D S 7) = 720 := by
  apply sum_hist_four D hD.1
  simpa [through, Design16.Bisection.multiplicity] using
    (Design16.Bisection.lower D hD ∅ (by simp))

end Design16.CutMarginals
