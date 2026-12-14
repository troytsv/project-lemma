module

public import Bala021.Families
public import Bala021.Expected

@[expose] public section

namespace Checked
open BalaPilot

theorem start_eq (t N : ℕ) (c : ℤ) : Independent.S t N c = discarded t N c := by
  unfold Independent.S discarded
  congr 1
  funext p
  by_cases hu : IsUnit (baseAt N p c)
  · simp [localStart, baseAt] at hu ⊢
    simp [hu]
  · simp only [localStart, nilStart, ite_eq_right hu]
    unfold baseAt at *
    congr 2

theorem period_eq (t N : ℕ) (c : ℤ) : Independent.D t N c = period t N c := by
  unfold Independent.D period
  congr 1
  funext p
  by_cases hu : IsUnit (baseAt N p c)
  · simp only [localPeriod, ite_eq_left hu, unitPeriod, ordinary, weight]
    unfold baseAt at *
    split <;> simp
  · simp only [localPeriod, signPeriod, ite_eq_right hu]
    unfold baseAt at *
    split <;> simp

theorem all : Independent.all := by
  unfold Independent.all
  simp only [start_eq, period_eq]
  exact global_iff

theorem pos : Independent.pos := by
  unfold Independent.pos
  simp only [period_eq]
  exact period_pos

theorem triangle : Independent.triangle := by
  unfold Independent.triangle
  simp only [start_eq, period_eq]
  exact triangle_iff

theorem square : Independent.square := by
  unfold Independent.square
  simp only [start_eq, period_eq]
  exact square_iff

theorem sharp (t N : ℕ) (c : ℤ) (ht : 0 < t) (hN : 0 < N) :
    0 < Independent.D t N c ∧
    (∀ n, Independent.S t N c < n →
      Independent.spacedSum t c (n+Independent.D t N c) ≡ Independent.spacedSum t c n [ZMOD (N : ℤ)]) ∧
    (∀ m e, 0 < e → (∀ n, m < n →
        Independent.spacedSum t c (n+e) ≡ Independent.spacedSum t c n [ZMOD (N : ℤ)]) →
      Independent.S t N c ≤ m ∧ Independent.D t N c ≤ e) := by
  rw [start_eq, period_eq]
  exact BalaPilot.sharp t N c ht hN

theorem five : Independent.five := @BalaPilot.five

end Checked
