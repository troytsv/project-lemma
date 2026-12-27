module

public import Lemma036.Roundings

@[expose] public section

open Real LatinRectangle
noncomputable section
namespace LatinFloor

variable {k n : ℕ}

/-- The input rows are read from left to right. Only the inverse
permutation puts a symbol in its actual column. -/
def entry_score (L : Fin k → Equiv.Perm (Fin n)) : ℚ :=
  ∑ x, ∑ y, if x < y then
    |(∑ i, |(((L i).symm x).val:ℚ) - ((L i).symm y).val|) -
      k * ((n:ℚ)+1) / 3| else 0

theorem column_iff (L : Fin k → Equiv.Perm (Fin n)) :
    (∀ j, Function.Injective (fun i => L i j)) ↔
    (∀ x, Function.Injective (fun i => (L i).symm x)) := by
  constructor
  · intro h x i r e
    change (L i).symm x = (L r).symm x at e
    apply h ((L i).symm x)
    change L i ((L i).symm x) = L r ((L i).symm x)
    rw [Equiv.apply_symm_apply,e,Equiv.apply_symm_apply]
  · intro h j i r e
    change L i j = L r j at e
    apply h (L i j)
    change (L i).symm (L i j) = (L r).symm (L i j)
    rw [Equiv.symm_apply_apply,e,Equiv.symm_apply_apply]

theorem cubic_on_entries (a : ℝ) (ha : 0 < a) (ht : a < 6/π^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ a*n →
        (∀ L : Fin k → Equiv.Perm (Fin n),
          (∀ j, Function.Injective (fun i => L i j)) →
            c*(n:ℝ)^3 ≤ (entry_score L : ℝ)) ∧
        ∃ B : Fin k → Equiv.Perm (Fin n),
          (∀ j, Function.Injective (fun i => B i j)) ∧
          (entry_score B : ℝ) ≤ C*(n:ℝ)^3 ∧
          ∀ L : Fin k → Equiv.Perm (Fin n),
            (∀ j, Function.Injective (fun i => L i j)) →
              entry_score B ≤ entry_score L := by
  obtain ⟨c,C,hc,hC,N,h⟩ := uniform_cubic a ha ht
  refine ⟨c,C,hc,hC,N,?_⟩
  intro n hn k hk hh
  obtain ⟨hl,B,hu,hmin⟩ := h n hn k hk hh
  refine ⟨fun L hL => hl ⟨_,(column_iff L).mp hL⟩, fun i => (B.pos i).symm, ?_, hu, ?_⟩
  · exact (column_iff _).mpr B.distinctColumns
  · exact fun L hL => hmin ⟨_,(column_iff L).mp hL⟩

end LatinFloor
end
