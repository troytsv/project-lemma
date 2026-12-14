module

public import Stars022.Sharp15

@[expose] public section

namespace Stars022Comparator

/-- The ratio bound for every covering, allowing repeated or empty blocks. -/
theorem maximum :
  ∀ (k v : ℕ), 2 ≤ v → 0 < k →
    ∀ blocks : Fin 15 → Finset (Fin v),
    (∀ i : Fin 15, (blocks i).card ≤ k) →
    (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ blocks i ∧ y ∈ blocks i) →
    8 * v ≤ 27 * k :=
  Stars15.Inverse.maximum

/-- At the ratio bound, a covering exists exactly when the capacity is divisible by 24. -/
theorem divisible :
  ∀ (v k : ℕ), 2 ≤ v → 0 < k → 8 * v = 27 * k →
    ((∃ blocks : Fin 15 → Finset (Fin v),
      (∀ i : Fin 15, (blocks i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ blocks i ∧ y ∈ blocks i)) ↔ 24 ∣ k) :=
  Stars15.Inverse.divisible

/-- The maximum order at each capacity from 27 onward. -/
theorem maximum47 :
  ∀ (k : ℕ), 27 ≤ k →
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v),
      (∀ i : Fin 15, (B i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ B i ∧ y ∈ B i)}
      (let a := 5*k/24
       max (3*k + 9*a/5) (4*k - 3*(a+1))) :=
  Stars15.Envelope.maximum47

/-- Greatest possible mass of a pairwise intersecting weighted family on fifteen labels. -/
theorem mass_max :
  IsGreatest {m : ℝ | ∃ (A : Finset (Finset (Fin 15))) (W : Finset (Fin 15) → ℝ),
    (∀ e ∈ A, ∀ f ∈ A, (e ∩ f).Nonempty) ∧
    (∀ e ∈ A, 0 ≤ W e) ∧
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) ≤ 1) ∧
    (∑ e ∈ A, W e) = m} (27 / 8 : ℝ) :=
  Stars15.Inverse.mass_max

end Stars022Comparator
