module

public import Five

@[expose] public section


namespace TwoWidths
open Splice Reader

def initial7 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 12 | 5 => 29 | 6 => 36 | _ => 39
def initial8 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 12 | 5 => 34 | 6 => 41 | 7 => 48 | _ => 55

def table7 (n : ℕ) := if n<8 then initial7 n else 6*n
def table8 (n : ℕ) := if n<9 then initial8 n else 8*n - loss (n%6)

theorem seven_rows (n m : ℕ) :
    (visits 7 n m ↔ m ≤ table7 n) ∧ (visits n 7 m ↔ m ≤ table7 n) := by
  by_cases h : n<8
  · have eq : table7 n=seven n := by interval_cases n <;> decide
    rw [eq]
    have c := Border.fullSeven n m
    exact ⟨c,(Physical.transpose n 7 m).trans c⟩
  · rw [table7,ite_eq_right h]
    exact checkSeven n m (by omega)

theorem eight_rows (n m : ℕ) :
    (visits 8 n m ↔ m ≤ table8 n) ∧ (visits n 8 m ↔ m ≤ table8 n) := by
  by_cases h : n<9
  · have eq : table8 n=eight n := by interval_cases n <;> decide
    rw [eq]
    have c := ShortEight.Last.fullEight n m
    exact ⟨c,(Physical.transpose n 8 m).trans c⟩
  · rw [table8,ite_eq_right h]
    exact checkEight n m (by omega)

theorem exact_maxima (n : ℕ) :
    IsGreatest {m | visits 7 n m} (table7 n) ∧ IsGreatest {m | visits 8 n m} (table8 n) :=
  ⟨⟨(seven_rows n _).1.mpr le_rfl,fun m h => (seven_rows n m).1.mp h⟩,
   ⟨(eight_rows n _).1.mpr le_rfl,fun m h => (eight_rows n m).1.mp h⟩⟩

theorem endpoints :
    (visits 7 7 39 ∧ ¬ visits 7 7 (6*7)) ∧
    (visits 8 8 55 ∧ ¬ visits 8 8 (8*8-loss (8%6))) ∧
    (visits 8 5 34 ∧ ¬ visits 8 5 35) ∧
    (visits 7 40 240 ∧ ¬ visits 7 40 241) := by
  refine ⟨?_,lastFailure,?_,?_⟩
  · rw [(seven_rows _ _).1,(seven_rows _ _).1]; decide
  · rw [(eight_rows _ _).1,(eight_rows _ _).1]; decide
  · rw [(seven_rows _ _).1,(seven_rows _ _).1]; decide

#print axioms seven_rows
#print axioms eight_rows
#print axioms exact_maxima
#print axioms endpoints
end TwoWidths
