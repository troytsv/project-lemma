module

public import Forced

@[expose] public section

namespace SixRow
def existsRun (h n m : ℕ) := ∃ p : Fin m → Fin h × Fin n, Function.Injective p ∧
    ∀ i j, i.val+1=j.val → ((p i).1.val - ((p j).1.val : ℤ))^2 +
      ((p i).2.val - ((p j).2.val : ℤ))^2 = 13

def bound (n : ℕ) := if n%4=2 then 6*n-4 else 6*n-3

theorem lengths (n m : ℕ) (hn : 14 ≤ n) :
    (existsRun 6 n m ↔ m ≤ bound n) ∧ (existsRun n 6 m ↔ m ≤ bound n) :=
  ⟨Improved.rectangle n m hn,Improved.swapped n m hn⟩

theorem last (m : ℕ) :
    (existsRun 6 13 m ↔ m ≤ 74) ∧ (existsRun 13 6 m ↔ m ≤ 74) :=
  ⟨Narrow.thirteen m,(Physical.transpose 13 6 m).trans (Narrow.thirteen m)⟩

theorem onset : IsLeast {b : ℕ | ∀ n ≥ b, ∀ m, existsRun 6 n m ↔ m ≤ bound n} 14 := by
  refine ⟨fun n h m => (lengths n m h).1,?_⟩
  intro b hb
  by_contra! h
  have bad := (hb 13 (by omega) 75).mpr (by decide)
  exact (by decide : ¬75 ≤ 74) ((last 75).1.mp bad)

theorem questions (m : ℕ) :
    (existsRun 6 20 m ↔ m ≤ 117) ∧ (existsRun 8 15 m ↔ m ≤ 111) :=
  Improved.kumar m

#print axioms lengths
#print axioms last
#print axioms onset
#print axioms questions
end SixRow
