module

public import ShortWidths

@[expose] public section

namespace Improved
open Zebra ShortWidths

theorem exists_max (n : ℕ) (hn : 14 ≤ n) : HasZebraPath 6 n (Caps.target n) := by
  by_cases h : 20 ≤ n
  · exact Caps.construction n h
  interval_cases n
  · exact found14
  · exact found15
  · exact found16
  · exact found17
  · exact found18
  · exact found19

theorem sharp (n m : ℕ) (hn : 14 ≤ n) :
    HasZebraPath 6 n m ↔ m ≤ Caps.target n := by
  constructor
  · intro p
    unfold Caps.target
    split
    · next r => have := Six.parity_upper r p; omega
    · have := Six.upper (by omega) p
      omega
  · intro k
    obtain ⟨_,hf⟩ := exists_max n hn
    exact ⟨_,path_shorten k hf⟩

theorem rectangle (n m : ℕ) (hn : 14 ≤ n) :
    (∃ f : Fin m → Fin 6 × Fin n, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔
      m ≤ (if n % 4 = 2 then 6*n-4 else 6*n-3) :=
  (Physical.sameDomain 6 n m).trans (sharp n m hn)

theorem swapped (n m : ℕ) (hn : 14 ≤ n) :
    (∃ f : Fin m → Fin n × Fin 6, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔
      m ≤ (if n % 4 = 2 then 6*n-4 else 6*n-3) :=
  (Physical.transpose n 6 m).trans (rectangle n m hn)

theorem kumar (m : ℕ) :
    (Physical.existsPath 6 20 m ↔ m ≤ 117) ∧
    (Physical.existsPath 8 15 m ↔ m ≤ 111) := ⟨rectangle 20 m (by decide), Physical.eight m⟩

theorem fails_plain : ¬Physical.existsPath 6 14 81 ∧ Physical.existsPath 6 15 87 := by
  constructor
  · exact fun h => (by decide : ¬81 ≤ 80) ((rectangle 14 81 (by decide)).mp h)
  · exact (rectangle 15 87 (by decide)).mpr (by decide)
#print axioms exists_max
#print axioms sharp
#print axioms rectangle
#print axioms swapped
#print axioms kumar
#print axioms fails_plain
#print axioms AllBoards.six_rows
#print axioms AllBoards.six_columns
end Improved
