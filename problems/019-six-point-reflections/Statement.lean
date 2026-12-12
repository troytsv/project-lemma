import Edition019

/-!
# Problem 019 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Reflection019.six_reflection_lower`. -/
def claim_six_reflection_lower : Prop :=
  ∀ (A : Finset ℤ), A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    26 ≤ ((Finset.product A A).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card

/-- Proof: `Reflection019.six_reflection_equality`. -/
def claim_six_reflection_equality : Prop :=
  ∀ (A : Finset ℤ), A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    (((Finset.product A A).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card = 26 ↔
      ∃ i : Fin 4, ∃ t d : ℤ, d ≠ 0 ∧ A = ((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4, 6, 9, 10},
    {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i).image (fun z : ℤ => t + d * z))

/-- Proof: `Reflection019.six_reflection_unique`. -/
def claim_six_reflection_unique : Prop :=
  ∀ (A : Finset ℤ), A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    (((Finset.product A A).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card = 26 ↔
      ∃! i : Fin 4, ∃ t d : ℤ, d ≠ 0 ∧ A = ((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4, 6, 9,
    10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i).image (fun z : ℤ => t + d
    * z))

/-- Proof: `Reflection019.extremalShape_spec`. -/
def claim_extremal_shape_physical : Prop :=
  ∀ (i : Fin 4),
    let B : Finset ℤ := ((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4, 6, 9, 10}, {0, 2, 3, 7, 8,
    10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i)
    B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image
    (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card = 26

/-- Proof: `Reflection019.extremalShape_pairwise_int`. -/
def claim_extremal_shapes_distinct_int : Prop :=
  Pairwise (fun i j : Fin 4 => ¬(∃ t d : ℤ, d ≠ 0 ∧ ((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4,
    6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i) = ((![({0, 1, 3, 7,
    9, 12} : Finset ℤ), {0, 1, 4, 6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 →
    Finset ℤ) j).image (fun z : ℤ => t + d * z)))

/-- Proof: `Reflection019.extremalShape_pairwise_rat`. -/
def claim_extremal_shapes_distinct_rat : Prop :=
  Pairwise (fun i j : Fin 4 => ¬(∃ t d : ℚ, d ≠ 0 ∧ (((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4,
    6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) i).image (fun z : ℤ =>
    (z : ℚ))) = (((![({0, 1, 3, 7, 9, 12} : Finset ℤ), {0, 1, 4, 6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0,
    2, 5, 6, 9, 11}] : Fin 4 → Finset ℤ) j).image (fun z : ℤ => (z : ℚ))).image (fun z : ℚ => t + d
    * z)))

/-- Proof: `Reflection019.exists_five_small`. -/
def claim_deletion_coverage : Prop :=
  ∀ {A : Finset ℚ}, A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) → ((Finset.product A A).image (fun q : ℚ × ℚ
    => 2 * q.1 - q.2)).card ≤ 26 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ℚ × ℚ => 2 * q.1 - q.2)).card
    ≤ 21

/-- Proof: `Reflection019.five_rigid`. -/
def claim_five_point_rigidity : Prop :=
  ∀ {B : Finset ℚ}, B.card = 5 →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) → ((Finset.product B B).image (fun q : ℚ × ℚ
    => 2 * q.1 - q.2)).card ≤ 21 →
    ∃ b ∈ Reflection019.fiveCatalogue, ∃ t d : ℚ, d ≠ 0 ∧
      B = (b.toFinset.image (fun z : ℤ => (z : ℚ))).image (fun z : ℚ => t + d * z)

/-- Proof: `Reflection019.fiveCatalogue_length_nodup`. -/
def claim_five_catalogue_size_and_distinctness : Prop :=
  Reflection019.fiveCatalogue.length = 144 ∧ Reflection019.fiveCatalogue.Nodup

/-- Proof: `Reflection019.fiveCatalogue_member_spec`. -/
def claim_five_catalogue_members : Prop :=
  ∀ {b : List ℤ}, b ∈ Reflection019.fiveCatalogue →
    b.length = 5 ∧ b.Pairwise (· < ·) ∧ b[0]? = some 0 ∧
    b.foldl (fun g z => Nat.gcd g z.natAbs) 0 = 1 ∧ b.toFinset.card = 5 ∧
    (∀ a ∈ b.toFinset, ∀ m ∈ b.toFinset, ∀ c ∈ b.toFinset, a + c = 2 * m → a = m) ∧ ((Finset.product
    b.toFinset b.toFinset).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card ≤ 21 ∧
    ∀ z ∈ b.toFinset, 0 ≤ z ∧ z ≤ 24

/-- Proof: `Reflection019.fiveCatalogue_attains_diameter`. -/
def claim_five_catalogue_diameter_attainment : Prop :=
  ∃ b ∈ Reflection019.fiveCatalogue, (0 : ℤ) ∈ b ∧ (24 : ℤ) ∈ b

/-- Proof: `Reflection019.fiveCatalogue_count_by_reflections`. -/
def claim_five_catalogue_reflection_counts : Prop :=
  (Reflection019.fiveCatalogue.filter (fun b => ((Finset.product b.toFinset b.toFinset).image (fun q
    : ℤ × ℤ => 2 * q.1 - q.2)).card = 19)).length = 2 ∧
  (Reflection019.fiveCatalogue.filter (fun b => ((Finset.product b.toFinset b.toFinset).image (fun q
    : ℤ × ℤ => 2 * q.1 - q.2)).card = 20)).length = 28 ∧
  (Reflection019.fiveCatalogue.filter (fun b => ((Finset.product b.toFinset b.toFinset).image (fun q
    : ℤ × ℤ => 2 * q.1 - q.2)).card = 21)).length = 114

/-- Proof: `Reflection019.Extension.coverage`. -/
def claim_sixth_point_physical_coverage : Prop :=
  ∀ {b : List ℤ} (z : ℚ),
    let points : List (ℤ × ℤ) := (0, 1) :: b.map (fun x => (x, 0))
    let laws := (points.flatMap (fun p => points.map (fun q => (2 * p.1 - q.1, 2 * p.2 -
    q.2)))).eraseDups
    let A := insert z (b.toFinset.image (fun x : ℤ => (x : ℚ)))
    26 < laws.toFinset.card → ((Finset.product A A).image (fun q : ℚ × ℚ => 2 * q.1 - q.2)).card ≤
    26 →
    ∃ t : ℤ, t ∈ (laws.flatMap (fun p => (laws.filter (fun q => p.2 ≠ q.2)).map
      (fun q => (q.1 - p.1) * (6 / (p.2 - q.2))))).eraseDups ∧ (t : ℚ) = 6 * z

/-- Proof: `Reflection019.Extension.crossing_mass`. -/
def claim_collision_multiplicity : Prop :=
  ∀ {b : List ℤ}, (Reflection019.Extension.laws b).Nodup → ∀ {z : ℚ} {t : ℤ}, (t : ℚ) = 6 * z →
    let A := insert z (b.toFinset.image (fun x : ℤ => (x : ℚ)))
    ((Finset.product A A).image (fun q : ℚ × ℚ => 2 * q.1 - q.2)).card ≤ 26 →
      (Reflection019.Extension.laws b).length - 26 ≤ (Reflection019.Extension.rootBag
    (Reflection019.Extension.laws b)).count t

/-- Proof: `PrimeReflections.exists_iff`. -/
def claim_prime_admissible_existence : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    (∃ A : Finset (ZMod p), A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b)) ↔ 19 ≤
    p

/-- Proof: `LiteralAudit019.raw_minimum`. -/
def claim_prime_minimum_physical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
    ((∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    m ≤ ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card) ∧
   (∃ A : Finset (ZMod p), A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = m)) ↔ 19 ≤ p ∧ m
    = (if p = 19 then 18 else if p = 23 ∨ p = 31 then 21
     else if p = 29 then 23 else if p = 37 then 24
     else if p = 41 ∨ p = 43 ∨ p = 47 then 25 else 26)

/-- Proof: `PrimeReflections.equality`. -/
def claim_prime_minimizers_all_orbits : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    ∀ A : Finset (ZMod p),
    (A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product A A).image
    (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = Classification019.value p) ↔
      ∃! xs : List ℕ, xs ∈ Classification019.winners p ∧ ∃ t d : ZMod p, d ≠ 0 ∧ A = ((xs.map (fun n
    : ℕ => (n : ZMod p))).toFinset).image (fun z : ZMod p => t + d * z)

/-- Proof: `PrimeReflections.exceptional_entries`. -/
def claim_prime_exceptional_entries : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    29 ≤ p → p ≤ 67 → ∃ n : ℕ, (p,n) ∈
    ([(29,4),(31,1),(37,2),(41,6),(43,4),(47,3),(53,8),(59,6),(61,5),(67,5)] : List (ℕ × ℕ)) ∧
      (Classification019.winners p).Nodup ∧ (Classification019.winners p).length = n ∧
      ∀ xs ∈ Classification019.winners p, let B : Finset (ZMod p) := (xs.map (fun n : ℕ => (n : ZMod
    p))).toFinset
      B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image
    (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = Classification019.value p

/-- Proof: `LiteralAudit019.exception_counts`. -/
def claim_prime_exception_class_counts : Prop :=
  ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ).map (fun p =>
    (Classification019.winners p).length) =
    [1, 1, 4, 1, 2, 6, 4, 3, 8, 6, 5, 5, 4]

/-- Proof: `PrimeReflections.sharp26`. -/
def claim_prime_minimum_from_53 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    53 ≤ p → ((∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a =
    b) →
    26 ≤ ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card) ∧
   (∃ A : Finset (ZMod p), A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = 26))

/-- Proof: `LiteralAudit019.raw_four`. -/
def claim_prime_four_classes_from_71 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    71 ≤ p → ∀ A : Finset (ZMod p), (A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b)
    ∧ ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = 26) ↔
    ∃! i : Fin 4, ∃ t d : ZMod p, d ≠ 0 ∧ A = ((![({0, 1, 3, 7, 9, 12} : Finset (ZMod p)), {0, 1, 4,
    6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset (ZMod p)) i).image (fun z
    : ZMod p => t + d * z)

/-- Proof: `LiteralAudit019.raw_mass`. -/
def claim_prime_minimizer_count : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    71 ≤ p → ∀ S : Finset (Finset (ZMod p)),
    (∀ A, A ∈ S ↔ A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product
    A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = 26) →
    S.card = 5 * p * (p - 1) / 2

/-- Proof: `LiteralAudit019.at71`. -/
def claim_prime_minimizer_count_at_71 : Prop :=
  (@Classification019.minimizers 71 ⟨by decide⟩).card = 12425

/-- Proof: `PrimeReflections.minimum_threshold`. -/
def claim_prime_score_cutoff : Prop :=
  ∀ q : ℕ, (∀ r : ℕ, r.Prime → q ≤ r → ((∀ A : Finset (ZMod r), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c
    ∈ A, a + c = 2 * b → a = b) →
    26 ≤ ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 * q.1 - q.2)).card) ∧
   (∃ A : Finset (ZMod r), A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
    ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 * q.1 - q.2)).card = 26))) ↔ 47 < q

/-- Proof: `PrimeReflections.class_threshold`. -/
def claim_prime_shape_cutoff : Prop :=
  ∀ q : ℕ, (∀ r : ℕ, ∀ [Fact r.Prime], q ≤ r → ∀ A : Finset (ZMod r), (A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈
    A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 *
    q.1 - q.2)).card = 26) ↔
    ∃! i : Fin 4, ∃ t d : ZMod r, d ≠ 0 ∧ A = (((![({0, 1, 3, 7, 9, 12} : Finset (ℤ)), {0, 1, 4, 6,
    9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset (ℤ)) i).image (fun n : ℤ =>
    (n : ZMod r))).image (fun z : ZMod r => t + d * z)) ↔ 67 < q

/-- Proof: `PrimeReflections.prime_thresholds`. -/
def claim_prime_cutoffs_exact_on_primes : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p.Prime →
    ((∀ r : ℕ, r.Prime → p ≤ r → ((∀ A : Finset (ZMod r), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a
    + c = 2 * b → a = b) →
    26 ≤ ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 * q.1 - q.2)).card) ∧
   (∃ A : Finset (ZMod r), A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
    ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 * q.1 - q.2)).card = 26))) ↔ 53 ≤ p) ∧
    ((∀ r : ℕ, ∀ [Fact r.Prime], p ≤ r → ∀ A : Finset (ZMod r), (A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c
    ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product A A).image (fun q : ZMod r × ZMod r => 2 * q.1 -
    q.2)).card = 26) ↔
    ∃! i : Fin 4, ∃ t d : ZMod r, d ≠ 0 ∧ A = (((![({0, 1, 3, 7, 9, 12} : Finset (ℤ)), {0, 1, 4, 6,
    9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset (ℤ)) i).image (fun n : ℤ =>
    (n : ZMod r))).image (fun z : ZMod r => t + d * z)) ↔ 71 ≤ p)

/-- Proof: `Classification019.last_lower_failure`. -/
def claim_prime_last_lower_counterexample : Prop :=
  let A : Finset (ZMod 47) := {0, 1, 3, 4, 10, 28}
  A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product A A).image (fun
    q : ZMod 47 × ZMod 47 => 2 * q.1 - q.2)).card = 25

/-- Proof: `Classification019.last_orbit_failure`. -/
def claim_prime_last_extra_orbit : Prop :=
  let A : Finset (ZMod 67) := {0, 1, 3, 21, 26, 36}
  A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧ ((Finset.product A A).image (fun
    q : ZMod 67 × ZMod 67 => 2 * q.1 - q.2)).card = 26 ∧
    ∀ i : Fin 4, ¬ (∃ t d : ZMod 67, d ≠ 0 ∧ A = (((![({0, 1, 3, 7, 9, 12} : Finset (ℤ)), {0, 1, 4,
    6, 9, 10}, {0, 2, 3, 7, 8, 10}, {0, 2, 5, 6, 9, 11}] : Fin 4 → Finset (ℤ)) i).image (fun n : ℤ
    => (n : ZMod 67))).image (fun z : ZMod 67 => t + d * z))

/-- Proof: `Orbits019.distinct_of_large`. -/
def claim_prime_four_shape_inequivalence : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    29 ≤ p → ∀ {i j : Fin 4}, (∃ t d : ZMod p, d ≠ 0 ∧ ((Reflection019.extremalShape i).image (fun n
    : ℤ => (n : ZMod p))) = ((Reflection019.extremalShape j).image (fun n : ℤ => (n : ZMod
    p))).image (fun z : ZMod p => t + d * z)) → i = j

/-- Proof: `Orbits019.stabilizer`. -/
def claim_prime_four_shape_stabilizers : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    29 ≤ p → ∀ (i : Fin 4) (t d : ZMod p),
    (d ≠ 0 ∧ ((Reflection019.extremalShape i).image (fun n : ℤ => (n : ZMod p))) =
    ((Reflection019.extremalShape i).image (fun n : ℤ => (n : ZMod p))).image (fun z : ZMod p => t +
    d * z)) ↔
    (t = 0 ∧ d = 1) ∨ (i ≠ 0 ∧ t = (((![12,10,10,11] : Fin 4 → ℤ) i : ℤ) : ZMod p) ∧ d = -1)

/-- Proof: `IntegerLift.five_model`. -/
def claim_prime_five_point_model : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    27 < p → ∀ {B : Finset (ZMod p)}, B.card = 5 → (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a =
    b) → ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21 →
    ∃ M : Finset ℤ, (M.card = 5 ∧ (0 : ℤ) ∈ M ∧ (∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) ∧
      (∃ t d : ZMod p, d ≠ 0 ∧ (M.image (fun n : ℤ => (n : ZMod p))) = (B).image (fun z : ZMod p =>
    t + d * z))) ∧ (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a + c = 2 * b → a = b) ∧
      (81 < p → ((Finset.product M M).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card =
    ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card)

/-- Proof: `IntegerLift.catalogue_iff`. -/
def claim_prime_five_point_catalogue : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    81 < p → ∀ B : Finset (ZMod p), (B.card = 5 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b)
    ∧ ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21) ↔
      ∃ b ∈ Reflection019.fiveCatalogue, ∃ t d : ZMod p, d ≠ 0 ∧ B = (b.toFinset.image (fun n : ℤ =>
    (n : ZMod p))).image (fun z : ZMod p => t + d * z)

/-- Proof: `SixthCross.physical_floor`. -/
def claim_prime_five_point_floor : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    81 < p → ∀ B : Finset (ZMod p), B.card = 5 → (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b)
    → ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21 → 19 ≤
    ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card

/-- Proof: `SixthCross.catalogue_root`. -/
def claim_prime_sixth_point_root : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    81 < p → ∀ (B : Finset (ZMod p)) (z : ZMod p), B.card = 5 → (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c =
    2 * b → a = b) →
    ((Finset.product B B).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21 →
    ((Finset.product (Insert.insert z B) (Insert.insert z B)).image (fun q : ZMod p × ZMod p => 2 *
    q.1 - q.2)).card ≤ 26 → z ∈ SixthCross.roots B

/-- Proof: `Transfer019.lift_root`. -/
def claim_prime_sixth_point_integral_lift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    ∀ {M : Finset ℤ} {w : ℤ} {z : ZMod p}, 0 ≤ w → (∀ a ∈ M, ∀ b ∈ M, a - b ≤ w) →
    z ∈ SixthCross.roots (M.image (fun n : ℤ => (n : ZMod p))) →
    ∃ n d : ℤ, (d : ZMod p) ≠ 0 ∧ 1 ≤ d.natAbs ∧ d.natAbs ≤ 3 ∧
      (n : ZMod p) = (d : ZMod p) * z ∧
      let N : Finset ℤ := Insert.insert n (M.image (fun x => d*x))
      ∀ a ∈ N, ∀ b ∈ N, a - b ≤ 3*w

/-- Proof: `Transfer019.six_model`. -/
def claim_prime_six_point_model : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    81 < p → ∀ {A : Finset (ZMod p)}, A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a =
    b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 26 →
      ∃ M : Finset ℤ, M.card = 6 ∧ (∀ a ∈ M, ∀ b ∈ M, a-b ≤ 72) ∧ (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a + c
    = 2 * b → a = b) ∧
        (∃ t d : ZMod p, d ≠ 0 ∧ A = (M.image (fun n : ℤ => (n : ZMod p))).image (fun z : ZMod p =>
    t + d * z)) ∧ ((Finset.product (M.image (fun n : ℤ => (n : ZMod p))) (M.image (fun n : ℤ => (n :
    ZMod p)))).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card = ((Finset.product A A).image
    (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card

/-- Proof: `Transfer019.six_no_wrap`. -/
def claim_prime_six_point_no_wrap : Prop :=
  ∀ {p : ℕ} [Fact p.Prime],
    216 < p → ∀ {A : Finset (ZMod p)}, A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a =
    b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 26 →
      ∃ M : Finset ℤ, M.card = 6 ∧ (∀ a ∈ M, ∀ b ∈ M, a-b ≤ 72) ∧ (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a + c
    = 2 * b → a = b) ∧
        (∃ t d : ZMod p, d ≠ 0 ∧ A = (M.image (fun n : ℤ => (n : ZMod p))).image (fun z : ZMod p =>
    t + d * z)) ∧ ((Finset.product M M).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card =
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card

/-- Proof: `SharpDeletion.integer_deletion`. -/
def claim_sharp_deletion_integers : Prop :=
  ∀ A : Finset (ℤ), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card
    ≤ 21

/-- Proof: `SharpDeletion.prime_deletion`. -/
def claim_sharp_deletion_prime_fields : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c =
    2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 -
    q.2)).card ≤ 21

/-- Proof: `SharpDeletion.sharp_input`. -/
def claim_sharp_deletion_input_cutoff : Prop :=
  ∀ m : ℕ, (∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈
    A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ m →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 -
    q.2)).card ≤ 21) ↔ m ≤ 27

/-- Proof: `SharpDeletion.sharp_output`. -/
def claim_sharp_deletion_output_cutoff : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈
    A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 -
    q.2)).card ≤ n) ↔ 21 ≤ n

/-- Proof: `CheckedDeletion.sharp_limits`. -/
def claim_sharp_deletion_no_stronger_bounds : Prop :=
  ¬ (∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a +
    c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 28 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 -
    q.2)).card ≤ 21) ∧ ¬ (∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀
    b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 -
    q.2)).card ≤ 20)

/-- Proof: `CheckedDeletion.endpoints`. -/
def claim_sharp_deletion_witnesses : Prop :=
  (let B : Finset (ZMod 37) := {14, 17, 26, 19, 25, 0}
   B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image
    (fun q : ZMod 37 × ZMod 37 => 2 * q.1 - q.2)).card = 27 ∧
   (∀ z ∈ B, 21 ≤ ((Finset.product (B.erase z) (B.erase z)).image (fun q : ZMod 37 × ZMod 37 => 2 *
    q.1 - q.2)).card) ∧
   ([14, 17, 26, 19, 25, 0] : List (ZMod 37)).map (fun z => ((Finset.product (B.erase z) (B.erase
    z)).image (fun q : ZMod 37 × ZMod 37 => 2 * q.1 - q.2)).card) = [21,21,22,23,21,22]) ∧
  (let B : Finset (ZMod 43) := {0, 3, 12, 5, 11, 25}
   B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image
    (fun q : ZMod 43 × ZMod 43 => 2 * q.1 - q.2)).card = 28 ∧
   ∀ z ∈ B, ((Finset.product (B.erase z) (B.erase z)).image (fun q : ZMod 43 × ZMod 43 => 2 * q.1 -
    q.2)).card = 22)

/-- Proof: `Edition019.exceptional_winner_rows`. -/
def claim_prime_printed_representatives : Prop :=
  ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ).map Classification019.winners =
      [[[0, 1, 3, 12, 14, 15]],
       [[0, 1, 3, 4, 11, 16]],
       [[0, 1, 3, 4, 10, 12], [0, 1, 3, 4, 10, 23], [0, 1, 3, 7, 17, 21], [0, 1, 3, 7, 19, 21]],
       [[0, 1, 3, 8, 12, 18]],
       [[0, 1, 3, 4, 10, 23], [0, 1, 3, 4, 12, 18]],
       [[0, 1, 3, 4, 11, 20], [0, 1, 3, 4, 11, 25], [0, 1, 3, 4, 13, 19], [0, 1, 3, 7, 25, 39], [0,
    1, 3, 9, 13, 36], [0, 1, 3, 9, 23, 39]],
       [[0, 1, 3, 4, 10, 26], [0, 1, 3, 4, 10, 30], [0, 1, 3, 9, 13, 29], [0, 1, 3, 15, 18, 24]],
       [[0, 1, 3, 4, 10, 28], [0, 1, 3, 8, 12, 26], [0, 1, 3, 19, 39, 41]],
       [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1,
    3, 4, 11, 31], [0, 1, 3, 9, 13, 29], [0, 1, 3, 9, 13, 36], [0, 1, 3, 13, 29, 49]],
       [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1,
    3, 9, 32, 44], [0, 1, 3, 17, 22, 28]],
       [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1,
    3, 9, 13, 38]],
       [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1,
    3, 21, 26, 36]]]

end RefereeStatement
