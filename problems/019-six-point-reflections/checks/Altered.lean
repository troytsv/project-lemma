import PrimeReflections

open Classification019

-- Each expression below should fail by the displayed comparison.
example (q : ℕ) : (∀ r : ℕ, r.Prime → q ≤ r → Minimum r 26) ↔ 46 < q :=
  PrimeReflections.minimum_threshold q

example (q : ℕ) : (∀ r : ℕ, ∀ [Fact r.Prime], q ≤ r → FourOnly r) ↔ 66 < q :=
  PrimeReflections.class_threshold q

example {p : ℕ} [Fact p.Prime] (hp : 71 ≤ p) : (minimizers p).card = 6*p*(p-1)/2 :=
  PrimeReflections.labelled hp
