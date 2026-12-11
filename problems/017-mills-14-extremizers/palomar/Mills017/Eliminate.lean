module

public import Mills017.EliminateLowDeficit
public import Mills017.EliminateHighRanks
public import Mills017.EliminateTwoQuints

@[expose] public section

open Finset L14

namespace Mills017.EqualityData

variable (z : EqualityData)

/-- A sparse extremizer has eleven four-edges, three five-edges and tight loads. -/
theorem extremalRanks :
    z.F.card = 11 ∧ z.G.card = 3 ∧ (∀ p ∈ z.G, p.card = 5) ∧
      z.H = 18 ∧ z.E = 18 ∧ z.D = 4 ∧ ∀ i, load z.s z.w i = 21 := by
  have hD : 4 ≤ z.D := le_of_not_gt z.false_of_deficit_lt_four
  have hF : z.F.card = 11 := by
    by_contra h
    obtain ⟨hf, a, b, hne, hg, ha, hb⟩ :=
      z.twoQuints_of_manyFour (by have hm := z.manyFour; omega) hD
    exact Mills017.twoQuints z hf hne hg ha hb
  have hdef : z.D = 55 - z.W + z.H := by norm_num [D, hF]
  have hm := z.hW
  have hW : z.W = 69 := rfl
  have hHE := z.high_le_excess
  have hE18 := z.excess_le
  have hH : z.H = 18 := by linarith
  have hE : z.E = 18 := by linarith
  have hD4 : z.D = 4 := by linarith
  have hnonneg (p : Edge) (hp : p ∈ z.G) :
      0 ≤ (((p.card : ℝ) - 5) * z.w p) := by
    have h : (5 : ℝ) ≤ p.card := by exact_mod_cast Nat.succ_le_of_lt (z.mem_G.mp hp).2
    exact mul_nonneg (sub_nonneg.mpr h) (z.hw p (z.highSubset hp)).le
  have hzero : (∑ p ∈ z.G, (((p.card : ℝ) - 5) * z.w p)) = 0 := by
    have heq : (∑ p ∈ z.G, (((p.card : ℝ) - 5) * z.w p)) = z.E - z.H := by
      rw [z.excessHigh, H, ← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      ring
    rw [heq, hE, hH, sub_self]
  have hrank (p : Edge) (hp : p ∈ z.G) : p.card = 5 := by
    have h := single_le_sum hnonneg hp
    rw [hzero] at h
    have hz := le_antisymm h (hnonneg p hp)
    have hv := (mul_eq_zero.mp hz).resolve_right (ne_of_gt (z.hw p (z.highSubset hp)))
    exact_mod_cast (sub_eq_zero.mp hv : (p.card : ℝ) = 5)
  have hmass : z.H ≤ (z.G.card : ℝ) * 9 := by
    calc
      _ ≤ ∑ _p ∈ z.G, (9 : ℝ) := sum_le_sum fun p hp => z.weightFive p hp (hrank p hp)
      _ = _ := by simp
  have hGlo : 2 ≤ z.G.card := by
    by_contra! h
    have h' : (z.G.card : ℝ) ≤ 1 := by exact_mod_cast (show z.G.card ≤ 1 by omega)
    linarith
  have hGhi : z.G.card ≤ 3 := by
    have hs := z.hs
    have hc := z.card_parts
    omega
  have hG : z.G.card = 3 := by
    by_contra h
    obtain ⟨a, b, hne, hg⟩ := card_eq_two.mp (show z.G.card = 2 by omega)
    have hag : a ∈ z.G := by simp [hg]
    have hbg : b ∈ z.G := by simp [hg]
    have weights : z.H = z.w a + z.w b := by simp [H, hg, hne]
    have wa : z.w a = 9 := by
      linarith [z.weightFive a hag (hrank a hag), z.weightFive b hbg (hrank b hbg)]
    exact z.false_of_saturatedPair (by omega) hne hg (hrank a hag) wa
  refine ⟨hF, hG, hrank, hH, hE, hD4, ?_⟩
  intro i
  linarith [z.loadLower i, z.hc i]

end Mills017.EqualityData
