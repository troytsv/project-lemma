import CompleteProof
import Verified

/-! Sharp reflection growth of six progression-free residues.
The inputs are arbitrary physical subsets of the field. -/
namespace PrimeReflections
open Classification019 Prime019 Transfer019
variable {p : ℕ} [Fact p.Prime]

/-- The first prime supporting an admissible six-set is 19. -/
theorem exists_iff :
    (∃ A : Finset (ZMod p), A.card = 6 ∧ ProgressionFree A) ↔ 19 ≤ p := by
  constructor
  · rintro ⟨A,hc,hf⟩
    by_contra! hp
    have := (existsSmallIff (by omega : p ≤ 23)).mp ⟨A,hc,hf⟩
    omega
  · intro hp
    obtain ⟨A,hc,hf,_⟩ := (minimum Scan019.verified hp).2
    exact ⟨A,hc,hf⟩

/-- Exact attainable minimum at every prime. -/
theorem sharp (m : ℕ) :
    ((∀ A : Finset (ZMod p), A.card = 6 → ProgressionFree A → m ≤ (reflections A).card) ∧
     (∃ A : Finset (ZMod p), A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = m)) ↔
    19 ≤ p ∧ m = value p := minimum_iff Scan019.verified m

/-- Exactly one listed representative up to translation and nonzero dilation. -/
theorem equality (A : Finset (ZMod p)) :
    (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = value p) ↔
    ∃! xs, xs ∈ winners p ∧ HasAffineShape A (pointSet p xs) :=
  all_orbits Scan019.verified A

/-- Every listed exceptional representative really attains the minimum. -/
theorem exceptional_entries (hp : 29 ≤ p) (hhi : p ≤ 67) :
    ∃ n, (p,n) ∈ Reps019.counts ∧ (winners p).Nodup ∧ (winners p).length = n ∧
      ∀ xs ∈ winners p, (pointSet p xs).card = 6 ∧ ProgressionFree (pointSet p xs) ∧
        (reflections (pointSet p xs)).card = value p := by
  obtain ⟨n,hn⟩ := Reps019.mem_counts Fact.out hp hhi
  have he : winners p = Reps019.reps p := by
    simp [winners,show ¬p < 19 by omega,show p ≠ 19 by omega,show p ≠ 23 by omega]
  have hv : value p = Reps019.score p := by
    simp [value,show p ≠ 19 by omega,show p ≠ 23 by omega]
  rw [he,hv]
  obtain ⟨hd,hl⟩ := Reps019.reps_nodup_and_count hn
  exact ⟨n,hn,hd,hl,fun _ h => Reps019.reps_spec hp hhi h⟩

theorem sharp26 (hp : 53 ≤ p) : Minimum p 26 := min26 Scan019.verified hp

theorem four_classes (hp : 71 ≤ p) (A : Finset (ZMod p)) :
    (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26) ↔
      ∃! i : Fin 4, HasAffineShape A (model p i) :=
  (stable Scan019.verified hp).2 A

theorem labelled (hp : 71 ≤ p) :
    (minimizers p).card = 5*p*(p-1)/2 := physical_mass Scan019.verified hp

/-- Integer lower cutoffs work exactly when they exceed the last failing prime. -/
theorem minimum_threshold (q : ℕ) :
    (∀ r : ℕ, r.Prime → q ≤ r → Minimum r 26) ↔ 47 < q :=
  lower_cutoff Scan019.verified q

theorem class_threshold (q : ℕ) :
    (∀ r : ℕ, ∀ [Fact r.Prime], q ≤ r → FourOnly r) ↔ 67 < q :=
  class_cutoff Scan019.verified q

/-- The two least prime thresholds, without a primality convention on the comparison variable above. -/
theorem prime_thresholds (h : p.Prime) :
    ((∀ r : ℕ, r.Prime → p ≤ r → Minimum r 26) ↔ 53 ≤ p) ∧
    ((∀ r : ℕ, ∀ [Fact r.Prime], p ≤ r → FourOnly r) ↔ 71 ≤ p) := by
  rw [minimum_threshold, class_threshold]
  constructor
  · refine ⟨fun hl => ?_,fun _ => by omega⟩
    by_contra! hlt
    interval_cases p <;> norm_num at h
  · refine ⟨fun hl => ?_,fun _ => by omega⟩
    by_contra! hlt
    interval_cases p <;> norm_num at h

#print axioms exists_iff
#print axioms sharp
#print axioms equality
#print axioms exceptional_entries
#print axioms sharp26
#print axioms four_classes
#print axioms labelled
#print axioms minimum_threshold
#print axioms class_threshold
#print axioms prime_thresholds
end PrimeReflections
