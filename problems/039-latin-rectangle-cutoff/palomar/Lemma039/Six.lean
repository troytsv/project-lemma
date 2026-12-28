module

public import Lemma039.FinitePhase
public import Lemma039.PrimeWidths

@[expose] public section

open Real LatinPhase LatinRectangle
noncomputable section
namespace LatinSelect

theorem six_rounding :
    ⌈(B 6:ℝ)/(6/π^2)⌉₊ = 40 ∧ ⌊(B 6:ℝ)/(6/π^2)⌋₊ = 39 := by
  obtain ⟨hl,hu⟩ := six_window
  have ha : 0 < 6/π^2 := by positivity
  have h₁ : 39 < 24/(6/π^2) := (lt_div_iff₀ ha).mpr (by linarith only [hu])
  have h₂ : 24/(6/π^2) < 40 := (div_lt_iff₀ ha).mpr (by linarith only [hl])
  rw [genuine_six.1, Nat.cast_ofNat, Nat.ceil_eq_iff (by decide : 40 ≠ 0),
    Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ 24/(6/π^2))]
  norm_num
  exact ⟨⟨h₁,h₂.le⟩,h₁.le,h₂⟩

/-- These are counts of the finite labels, without a Latin completion premise. -/
theorem six_full {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)} (hT : Transversal T) :
    B 6 = 24 ∧ Fintype.card (H 6) = 36 ∧
    2 * (rows 6 T).card = 24 * (p-1) ∧
    2 * (symbols (H 6) T).card = 36 * (p-1) ∧
    ((rows 6 T).card:ℝ) / (symbols (H 6) T).card = 2/3 := by
  have hc : Fintype.card (H 6) = 36 := by norm_num [card_H]
  have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hT.positive.ne'
  refine ⟨genuine_six.1,hc,?_,?_,?_⟩
  · rw [row_count,genuine_six.1,← hT.card]; ring
  · rw [symbol_count,hc,← hT.card]; ring
  · rw [row_count,symbol_count,genuine_six.1,hc,Nat.cast_mul,Nat.cast_mul]
    push_cast
    apply (div_eq_div_iff (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) ht)
      (by norm_num : (3:ℝ) ≠ 0)).mpr
    ring

/-- With the same p = 5 transversal, three extra classes overshoot the
cutoff while four put the physical ratio strictly below it. -/
theorem six_five :
    Transversal pair5 ∧ (rows 6 pair5).card = 48 ∧ (symbols (H 6) pair5).card = 72 ∧
    ∃ S U : Finset (H 6), Stable Neg.neg S ∧ Stable Neg.neg U ∧
      S.card = 3 ∧ U.card = 4 ∧
      (symbols (Copies S) pair5).card = 78 ∧ (symbols (Copies U) pair5).card = 80 ∧
      ¬ ((rows 6 pair5).card:ℝ) / (symbols (Copies S) pair5).card ≤ 6/π^2 ∧
      ((rows 6 pair5).card:ℝ) / (symbols (Copies U) pair5).card < 6/π^2 := by
  obtain ⟨S,hs,hS⟩ := phase_subset 6 3 (by decide)
  obtain ⟨U,hu,hU⟩ := phase_subset 6 4 (by decide)
  have ht : pair5.card = 2 := by decide
  have hr : (rows 6 pair5).card = 48 := by norm_num [row_count,genuine_six.1,ht]
  have h₀ : (symbols (H 6) pair5).card = 72 := by norm_num [symbol_count,card_H,ht]
  have h₁ : (symbols (Copies S) pair5).card = 78 := by
    norm_num [symbol_count,card_copies,hs,ht]
  have h₂ : (symbols (Copies U) pair5).card = 80 := by
    norm_num [symbol_count,card_copies,hu,ht]
  refine ⟨pair5_transversal,hr,h₀,S,U,hS,hU,hs,hu,h₁,h₂,?_,?_⟩
  · rw [hr,h₁,not_le]
    push_cast
    linarith only [six_window.2]
  · rw [hr,h₂]
    push_cast
    linarith only [six_window.1]

/-- m=6,C=36 uses no duplicates. The finite 48 by 72 label control is
separate from this limiting statement about genuine Latin rectangles. -/
theorem exact_two_thirds (h : Estimate14) (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let k := 24 * ((p-1)/2)
      let n := 36 * ((p-1)/2)
      5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ 3*k = 2*n ∧ (k:ℝ)/n = 2/3 ∧
      ∃ L : Rectangle k n, score L < ε := by
  obtain ⟨P,hP⟩ := copy_width h (m:=6) (C:=36) (by decide) (by decide) (by decide) (half_pos he)
  rw [genuine_six.1] at hP
  refine ⟨P, ?_⟩
  intro p hp hpr
  obtain ⟨hp5,hk,hn,ht,hr,L,hL⟩ := hP p hp hpr
  refine ⟨hp5,hk,hn,ht,by omega, hr.trans (by norm_num), L, ?_⟩
  exact lt_of_le_of_lt hL (by norm_num; linarith)

end LatinSelect
end
