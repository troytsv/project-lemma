import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Local prices of indexed columns. The size is the original column size. -/
namespace RealPrice

def Valid (s : ℕ) (x : ℝ) : Prop :=
  1 ≤ s ∧ s ≤ 5 ∧ 0 < x ∧ 20 * x + 4 * (s : ℝ) < 21

noncomputable def B (s : ℕ) (x : ℝ) : ℝ :=
  2 + (20 - 11 * (s : ℝ) / 4) * x

noncomputable def rate (s : ℕ) (x : ℝ) : ℝ :=
  if s = 3 then max 0 ((47 * x - 19) / (12 * (1 - x)))
  else if s = 4 then 9 * x / (4 * (1 - x)) else 0

noncomputable def C (s : ℕ) (x : ℝ) : ℝ := B s x + x * rate s x

variable {ι : Type*}

def Good (S : Finset ι) (s : ι → ℕ) (x : ι → ℝ) (h : ℕ) : Prop :=
  ∀ i ∈ S, Valid (s i) (x i) ∧ h ≤ s i

noncomputable def mass (S : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ S, x i

noncomputable def cost (S : Finset ι) (s : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, C (s i) (x i)

end RealPrice
