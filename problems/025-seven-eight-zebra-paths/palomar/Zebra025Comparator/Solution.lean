module

public import Schedule

/-!
# Longest zebra paths on seven and eight rows

Each path visits distinct squares with consecutive squared distance 13.
Crossings are allowed. Length counts squares, including the starting one.
Coordinates and visit indices begin at zero.
-/

@[expose] public section

namespace Zebra025Comparator

/-- All attainable lengths on seven rows, in either orientation. -/
theorem sizes7 :
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n)) ∧
    ((∃ f : Fin m → Fin n × Fin 7, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n)) :=
  ZebraWidths.sizes7

/-- All attainable lengths on eight rows, in either orientation. -/
theorem sizes8 :
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0)) ∧
    ((∃ f : Fin m → Fin n × Fin 8, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0)) :=
  ZebraWidths.sizes8

/-- Corresponding maxima with both endpoints free. -/
theorem maxima :
  ∀ n : ℕ,
    IsGreatest {m | (∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (if n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n) ∧
    IsGreatest {m | (∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (if n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0) :=
  ZebraWidths.maxima

/-- The least starting widths for the two permanent formulas are eight and nine. -/
theorem onset :
  IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | (∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (6*n)} 8 ∧
  IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | (∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (8*n - (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0)} 9 :=
  ZebraWidths.onset

/-- The starting colour of every 39-square path on the seven-row square. -/
theorem minority :
  ∀ f : Fin 39 → Fin 7 × Fin 7,
    (Function.Injective f ∧ ∀ i j : Fin 39, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) → ((f 0).1.val + (f 0).2.val) % 2 = 1 :=
  Corners.minority

/-- Optimality at width fifteen on eight rows. -/
theorem original :
  (∃ f : Fin 111 → Fin 8 × Fin 15, Function.Injective f ∧ ∀ i j : Fin 111, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ∧ ¬ (∃ f : Fin 112 → Fin 8 × Fin 15, Function.Injective f ∧ ∀ i j : Fin 112, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) :=
  Reader.original

/-- The corresponding eight-row bound at width twenty-one. -/
theorem nextCase :
  (∃ f : Fin 159 → Fin 8 × Fin 21, Function.Injective f ∧ ∀ i j : Fin 159, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ∧ ¬ (∃ f : Fin 160 → Fin 8 × Fin 21, Function.Injective f ∧ ∀ i j : Fin 160, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) :=
  Reader.nextCase

/-- At least a billion different sets of visited squares at width forty on seven rows. -/
theorem billion :
  ∃ family : Fin 1073741824 → Fin 240 → Fin 7 × Fin 40,
    (∀ u, (Function.Injective (family u) ∧ ∀ i j : Fin 240, i.val + 1 = j.val →
      (((family u) i).1.val - (((family u) j).1.val : ℤ)) ^ 2 + (((family u) i).2.val - (((family u) j).2.val : ℤ)) ^ 2 = 13) ∧ family u 0 = (1,0) ∧ family u 239 = (5,1)) ∧
    Function.Injective (fun j => Set.range (family j)) ∧ ¬ (∃ f : Fin 241 → Fin 7 × Fin 40, Function.Injective f ∧ ∀ i j : Fin 241, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) :=
  Choices.billion

/-- The starting colour determines exactly which visits use the middle three rows. -/
theorem schedule :
  ∀ (n : ℕ) (_hn : 8 ≤ n) (f : Fin (6*n) → Fin 7 × Fin n), (Function.Injective f ∧ ∀ i j : Fin (6*n), i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) →
    ∀ i : Fin (6*n), (2 ≤ (f i).1.val ∧ (f i).1.val ≤ 4) ↔
    (i.val < 2*((3*n +
      ((f ⟨0, Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 7) _hn)⟩).1.val +
       (f ⟨0, Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 7) _hn)⟩).2.val) % 2)/2) ∧ i.val%2=1) ∨
    (2*((3*n +
      ((f ⟨0, Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 7) _hn)⟩).1.val +
       (f ⟨0, Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 7) _hn)⟩).2.val) % 2)/2) ≤ i.val ∧ i.val%2=0) :=
  ZebraWidths.schedule

/-- Independent switches yield distinct visited sets with common endpoints. -/
theorem family :
  ∀ (n : ℕ) (_hn : 10 ≤ n),
    ∃ (f : (Fin (6 * ((n-10)/6)) → Bool) → Fin (6*n) → Fin 7 × Fin n) (x y : Fin 7 × Fin n),
      (∀ s, (Function.Injective (f s) ∧ ∀ i j : Fin (6*n), i.val + 1 = j.val →
      (((f s) i).1.val - (((f s) j).1.val : ℤ)) ^ 2 + (((f s) i).2.val - (((f s) j).2.val : ℤ)) ^ 2 = 13) ∧
         f s ⟨0, Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 9) _hn)⟩ = x ∧
         f s ⟨6*n-1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.succ_pos 9) _hn)) (Nat.succ_pos 0)⟩ = y) ∧
      Function.Injective (fun s => Set.range (f s)) :=
  Splice.Windows.family

end Zebra025Comparator
