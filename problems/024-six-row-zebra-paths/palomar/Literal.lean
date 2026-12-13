module

public import Bound
public import Physical

@[expose] public section

namespace SixRows

theorem upper (n m : ℕ) (hn : 2 ≤ n)
    (f : Fin m → Fin 6 × Fin n) (inj : Function.Injective f)
    (moves : ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) :
    m + 3 ≤ 6*n :=
  Zebra.Six.upper hn ⟨f,(Physical.samePath f).mpr ⟨inj,moves⟩⟩

theorem exact_length (q m : ℕ) :
    (∃ f : Fin m → Fin 6 × Fin (20 + 12*q), Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔ m ≤ 117 + 72*q :=
  (Physical.sameDomain 6 (20+12*q) m).trans (Zebra.Six.possible q m)

theorem full (q : ℕ) : Physical.existsPath 6 (20+12*q) (117+72*q) :=
  (exact_length q _).mpr le_rfl

theorem next_impossible (q : ℕ) : ¬ Physical.existsPath 6 (20+12*q) (118+72*q) :=
  fun h => (show ¬ 118 + 72*q ≤ 117 + 72*q by omega) ((exact_length q _).mp h)

theorem transpose (q m : ℕ) : Physical.existsPath (20+12*q) 6 m ↔ m ≤ 117 + 72*q := by
  constructor
  · rintro ⟨f,h⟩
    exact (exact_length q m).mp ⟨_,Physical.swap h⟩
  · intro h
    obtain ⟨f,g⟩ := (exact_length q m).mpr h
    exact ⟨_,Physical.swap (f:=f) g⟩

theorem width_two : ¬ Physical.existsPath 6 2 2 := by
  rintro ⟨f,_,h⟩
  have hs := (Physical.sameStep _ _).mpr (h 0 1 rfl)
  let d := fun (u v : ℕ) => max u v - min u v
  change (d (f 0).1.val (f 1).1.val = 2 ∧ d (f 0).2.val (f 1).2.val = 3) ∨
    (d (f 0).1.val (f 1).1.val = 3 ∧ d (f 0).2.val (f 1).2.val = 2) at hs
  unfold d at hs
  omega

#check upper
#check exact_length
#print axioms upper
#print axioms exact_length
#print axioms full
#print axioms next_impossible
#print axioms transpose
#print axioms width_two
end SixRows
