module

public import Lemma031.Boundary78
public import Lemma031.Grid78
public import Lemma031.Other78
public import Lemma031.Larger78

@[expose] public section

open Finset
namespace Stars15.Small

open Inverse

/-- Capacity zero or one cannot cover a pair. At 26 the eventual
formula loses exactly one point. -/
def answer (k : ℕ) : ℕ := if k < 2 then 1 else if k = 26 then 86 else target k

theorem singleton (k : ℕ) : Fits 15 1 k :=
  ⟨fun _ => ∅,by simp,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩

theorem lower (k : ℕ) : Fits 15 (answer k) k := by
  by_cases large : 27 ≤ k
  · rw [answer,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact build k large
  have bound : k ≤ 26 := by omega
  interval_cases k
  · exact singleton 0
  · exact singleton 1
  · exact fit6
  · exact fit9
  · exact fit13
  · exact fit16
  · exact fit19
  · exact fit22
  · exact fit26
  · exact fit30
  · exact fit33
  · exact fit36
  · exact fit39
  · exact fit43
  · exact fit47
  · exact fit50
  · exact fit53
  · exact fit56
  · exact fit60
  · exact fit64
  · exact fit67
  · exact fit70
  · exact fit73
  · exact fit77
  · exact fit81
  · exact fit84
  · exact fit86

theorem attain56 : Fits 15 56 17 := fit56
theorem attain86 : Fits 15 86 26 := fit86

theorem sharp16 {v k : ℕ} (no : ¬Fits 15 v k) (yes : Fits 16 v k) :
    ∀ m, Fits m v k ↔ 16 ≤ m := by
  intro m
  constructor
  · intro h
    by_contra! lt
    exact no (add_sets h (by omega))
  exact add_sets yes

theorem sixteen57 (m : ℕ) : (∃ B : Fin m → Finset (Fin 57), (∀ i, (B i).card = 17) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔ 16 ≤ m := by
  have c := sharp16 (v := 57) (k := 17) exclude57 (restrict fit58 (by decide)) m
  constructor
  · rintro ⟨B,s,h⟩
    exact c.mp ⟨B,fun i => (s i).le,h⟩
  exact fun h => pad_sets (c.mpr h) (by decide)

theorem sixteen87 (m : ℕ) : (∃ B : Fin m → Finset (Fin 87), (∀ i, (B i).card = 26) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔ 16 ≤ m := by
  have c := sharp16 (v := 87) (k := 26) exclude87 (restrict fit89 (by decide)) m
  constructor
  · rintro ⟨B,s,h⟩
    exact c.mp ⟨B,fun i => (s i).le,h⟩
  exact fun h => pad_sets (c.mpr h) (by decide)

end Stars15.Small
