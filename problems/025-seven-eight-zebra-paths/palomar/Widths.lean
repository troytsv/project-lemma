module

public import WindowFamily
public import Billion

@[expose] public section


namespace ZebraWidths
open Reader

/-- Tables read independently, including the empty board. -/
def seven (n : ℕ) : ℕ :=
  if n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n

def holes (n : ℕ) := (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0

def eight (n : ℕ) : ℕ :=
  if n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - holes n

theorem same7 (n : ℕ) : seven n = TwoWidths.table7 n := by
  by_cases h : n < 8
  · interval_cases n <;> decide
  · simp [seven,TwoWidths.table7,h]

theorem same8 (n : ℕ) : eight n = TwoWidths.table8 n := by
  by_cases h : n < 9
  · interval_cases n <;> decide
  · simp only [eight,TwoWidths.table8,ite_eq_right h,holes]
    have hn := Nat.mod_lt n (show 0 < 6 by decide)
    interval_cases e : n % 6 <;> rfl

theorem sizes7 (n m : ℕ) :
    (visits 7 n m ↔ m ≤ seven n) ∧ (visits n 7 m ↔ m ≤ seven n) := by
  rw [same7]
  exact TwoWidths.seven_rows n m

theorem sizes8 (n m : ℕ) :
    (visits 8 n m ↔ m ≤ eight n) ∧ (visits n 8 m ↔ m ≤ eight n) := by
  rw [same8]
  exact TwoWidths.eight_rows n m

theorem maxima (n : ℕ) :
    IsGreatest {m | visits 7 n m} (seven n) ∧ IsGreatest {m | visits 8 n m} (eight n) := by
  rw [same7,same8]
  exact TwoWidths.exact_maxima n

theorem onset :
    IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | visits 7 n m} (6*n)} 8 ∧
    IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | visits 8 n m} (8*n - holes n)} 9 := by
  constructor
  · constructor
    · intro n hn
      simpa [seven,show ¬ n < 8 by omega] using (maxima n).1
    · intro a ha
      by_contra! h
      exact TwoWidths.endpoints.1.2 (ha 7 (by omega)).1
  · constructor
    · intro n hn
      simpa [eight,show ¬ n < 9 by omega] using (maxima n).2
    · intro a ha
      by_contra! h
      exact Reader.lastFailure.2 (ha 8 (by omega)).1

#print axioms sizes7
#print axioms sizes8
#print axioms maxima
#print axioms onset
end ZebraWidths
