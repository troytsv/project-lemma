module

public import Lemma033.NutDegreeSpec
public import Lemma033.NutDegreeLaw

@[expose] public section

/-- On a set of relative density one among odd n, the least attainable regular degree is twice the least prime factor of n. -/
theorem Lemma033Comparator.least_almost :
  DegreeSpec.almost (fun n => DegreeSpec.minimum (2*n.minFac) n) :=
  @NutDensity.minimum_almost

/-- For each fixed positive even d the odd orders admitting degree d have relative density 1 − 2φ(d)/d, where φ is Euler’s totient function. -/
theorem Lemma033Comparator.degree_density :
  ∀ {d : ℕ}, 0 < d → Even d →
    DegreeSpec.onOdd (fun n => DegreeSpec.existsAt n d) (1-2*(d.totient:ℝ)/d) :=
  @NutDensity.degree_density

/-- For odd n and d ≤ 8, existence holds exactly when d = 6 and n = 3m for an odd composite m. -/
theorem Lemma033Comparator.through_eight :
  ∀ {n d : ℕ}, Odd n → d ≤ 8 →
    (DegreeSpec.existsAt n d ↔ d=6 ∧ ∃ m : ℕ, n=3*m ∧ Odd m ∧ 3 ≤ m ∧ ¬ Nat.Prime m) :=
  @NutDensity.spectrum

/-- Among odd n, the proportion for which the least regular degree at order 17n is 34 tends to 384/1001. -/
theorem Lemma033Comparator.seventeen_minimum :
  DegreeSpec.onOdd (fun n => DegreeSpec.minimum 34 (17*n)) (384/1001) :=
  @NutDensity.seventeen_density
