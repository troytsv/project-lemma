import Reflection019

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

end RefereeStatement
