import C16Sharp

/-!
# Problem 040 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Capacity16.threshold`. -/
def claim_threshold : Prop :=
  ∀ (k v : Nat), 3 ≤ k → ((∃ slots : Fin 16 → Finset (Fin v), (∀ i : Fin 16, (slots i).card ≤ k) ∧ ∀
    a b : Fin v, a ≠ b → ∃ i : Fin 16, a ∈ slots i ∧ b ∈ slots i) ↔ v ≤ (if k = 13 then 44 else 31 *
    k / 9 - (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1 else 0)))

/-- Proof: `Capacity16.design`. -/
def claim_design : Prop :=
  ∀ (k v : Nat), 3 ≤ k → k ≤ v → ((∃ blocks : Finset (Finset (Fin v)), blocks.card ≤ 16 ∧ (∀ U ∈
    blocks, U.card = k) ∧ ∀ a b : Fin v, a ≠ b → ∃ U ∈ blocks, a ∈ U ∧ b ∈ U) ↔ v ≤ (if k = 13 then
    44 else 31 * k / 9 - (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1 else 0)))

/-- Proof: `Capacity16.local_bound`. -/
def claim_local_bound : Prop :=
  ∀ {k v : Nat} {types : Finset (Finset Nat)} {count : Finset Nat → Nat}, Capacity16.Weighted k v
    types count → 3 ≤ k → 41 * k ≤ 12 * v → 7 ≤ (types.filter (fun U => U.card = 4)).card → (∀ U ∈
    types, 4 ≤ U.card) → (24 * k ≤ 7 * v → 5 * v ≤ 15 * k + 12 * ((4 * k - v) / 3) ∨ 4 * v ≤ 13 * k
    + 4 * ((4 * k - v) / 3) ∨ (7 * v = 24 * k ∧ 21 ∣ k)) ∧ ¬ ((k = 19 ∧ v = 65) ∨ (k = 24 ∧ v = 82)
    ∨ (k = 40 ∧ v = 137))

/-- Proof: `Capacity16.weighted_iff`. -/
def claim_fields : Prop :=
  ∀ (k v : Nat) (A : Finset (Finset Nat)) (w : Finset Nat → Nat),
    Capacity16.Weighted k v A w ↔
    (∀ S ∈ A, S ⊆ Finset.range 16) ∧
    (∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty) ∧
    (∀ S ∈ A, 0 < w S) ∧
    (∑ S ∈ A, w S) = v ∧
    (∀ i ∈ Finset.range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ k)

/-- Proof: `Capacity16.attain`. -/
def claim_lower : Prop :=
  ∀ k v : Nat, 3 ≤ k → v ≤ (if k = 13 then 44 else 31*k/9 - (if k%27 ∈
    [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)) → (∃ B : (Fin 16 → Finset (Fin v)), ((∀ j :
    Fin 16, (B j).card ≤ k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j))

/-- Proof: `Eight.no_cover`. -/
def claim_exclusion : Prop :=
  ¬ (∃ B : (Fin 16 → Finset (Fin 27)), ((∀ j : Fin 16, (B j).card ≤ 8) ∧
    ∀ x y : Fin 27, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j))

/-- Proof: `Capacity16.price_from_local`. -/
def claim_price : Prop :=
  (∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Capacity16.Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v →
    7 ≤ (A.filter (fun S => S.card = 4)).card → (∀ S ∈ A, 4 ≤ S.card) →
    (24*k ≤ 7*v → (let d := (4*k-v)/3; 5*v ≤ 15*k+12*d ∨ 4*v ≤ 13*k+4*d ∨ (7*v = 24*k ∧ 21 ∣ k))) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)) →
  ∀ k v : Nat, 3 ≤ k → 24*k ≤ 7*v → ∀ B : (Fin 16 → Finset (Fin v)), ((∀ j : Fin 16, (B j).card ≤ k)
    ∧
    ∀ x y : Fin v, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j) → (let d := (4*k-v)/3; 5*v ≤ 15*k+12*d ∨
    4*v ≤ 13*k+4*d ∨ (7*v = 24*k ∧ 21 ∣ k))

/-- Proof: `Capacity16.absent_from_local`. -/
def claim_absent : Prop :=
  (∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Capacity16.Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v →
    7 ≤ (A.filter (fun S => S.card = 4)).card → (∀ S ∈ A, 4 ≤ S.card) →
    (24*k ≤ 7*v → (let d := (4*k-v)/3; 5*v ≤ 15*k+12*d ∨ 4*v ≤ 13*k+4*d ∨ (7*v = 24*k ∧ 21 ∣ k))) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)) →
  ∀ k v : Nat, (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) → ¬ (∃ B : (Fin 16 → Finset
    (Fin v)), ((∀ j : Fin 16, (B j).card ≤ k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j))

/-- Proof: `Capacity16.maximum_from_local`. -/
def claim_max : Prop :=
  (∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Capacity16.Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v →
    7 ≤ (A.filter (fun S => S.card = 4)).card → (∀ S ∈ A, 4 ≤ S.card) →
    (24*k ≤ 7*v → (let d := (4*k-v)/3; 5*v ≤ 15*k+12*d ∨ 4*v ≤ 13*k+4*d ∨ (7*v = 24*k ∧ 21 ∣ k))) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)) →
  ∀ k v : Nat, 3 ≤ k → ((∃ B : (Fin 16 → Finset (Fin v)), ((∀ j : Fin 16, (B j).card ≤ k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j)) ↔ v ≤ (if k = 13 then 44 else 31*k/9 -
    (if k%27 ∈ [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)))

/-- Proof: `Capacity16.full_iff`. -/
def claim_extend : Prop :=
  ∀ k v : Nat, 3 ≤ k → k ≤ v → ((∃ B : (Fin 16 → Finset (Fin v)), ((∀ j : Fin 16, (B j).card ≤ k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ j : Fin 16, x ∈ B j ∧ y ∈ B j)) ↔ (∃ D : Finset (Finset (Fin v)),
    D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S))

/-- Proof: `Capacity16.full_attain`. -/
def claim_achieve : Prop :=
  ∀ k v : Nat, 3 ≤ k → k ≤ v → v ≤ (if k = 13 then 44 else 31*k/9 - (if k%27 ∈
    [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)) → (∃ D : Finset (Finset (Fin v)), D.card ≤ 16
    ∧ (∀ S ∈ D, S.card = k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S)

/-- Proof: `Capacity16.distinct_from_local`. -/
def claim_distinct : Prop :=
  (∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Capacity16.Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v →
    7 ≤ (A.filter (fun S => S.card = 4)).card → (∀ S ∈ A, 4 ≤ S.card) →
    (24*k ≤ 7*v → (let d := (4*k-v)/3; 5*v ≤ 15*k+12*d ∨ 4*v ≤ 13*k+4*d ∨ (7*v = 24*k ∧ 21 ∣ k))) ∧
    ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)) →
  ∀ k v : Nat, 3 ≤ k → k ≤ v → ((∃ D : Finset (Finset (Fin v)), D.card ≤ 16 ∧ (∀ S ∈ D, S.card = k)
    ∧
    ∀ x y : Fin v, x ≠ y → ∃ S ∈ D, x ∈ S ∧ y ∈ S) ↔ v ≤ (if k = 13 then 44 else 31*k/9 - (if k%27 ∈
    [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)))

/-- Proof: `Capacity16.IntegerExit.presentations`. -/
def claim_named_rows : Prop :=
  Heavy16.Certificate.pencils7 = Capacity16.Pencil7.pencils7 ∧ Heavy16.Certificate.grid7 =
    Capacity16.Grid.grid7 ∧ Heavy16.Certificate.fourth7 = Capacity16.Tetra.seven

/-- Proof: `Capacity16.IntegerExit.transport`. -/
def claim_whole_family : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → ∀ f
    : Equiv.Perm Nat, (∀ i, 16 ≤ i → f i = i) → Capacity16.Weighted k v (A.image (fun S => S.image
    f)) (fun S => w (S.image f.symm)) ∧ (∀ S : Finset Nat, w ((S.image f).image f.symm) = w S) ∧ (∀
    i : Nat, Capacity16.Weighted.load (A.image (fun S => S.image f)) (fun S => w (S.image f.symm))
    (f i) = Capacity16.Weighted.load A w i) ∧ Capacity16.Weighted.fours (A.image (fun S => S.image
    f)) = (A.filter (fun S => S.card = 4)).image (fun S => S.image f)

/-- Proof: `Capacity16.IntegerExit.first`. -/
def claim_eight_integer : Prop :=
  ∀ {k v : Nat}, 5*v ≤ 15*k + 12*((4*k-v)/3) → (24*k ≤ 7*v → let a := (4*k-v)/3; 5*v ≤ 15*k + 12*a ∨
    4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v =
    137)

/-- Proof: `Capacity16.IntegerExit.second`. -/
def claim_same_triangle : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, ∀ {r : Nat}, 0 < k →
    Capacity16.Pencil7.Normal k v r A w → (r = 0 → Capacity16.Pencil7.Branch.Triangle A) → (24*k ≤
    7*v → let a := (4*k-v)/3; 5*v ≤ 15*k + 12*a ∨ 4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k =
    19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

/-- Proof: `Capacity16.IntegerExit.third`. -/
def claim_grid_equality : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → 3 ≤
    k → 41*k ≤ 12*v → Capacity16.Weighted.fours A = Capacity16.Grid.grid7 → (24*k ≤ 7*v → let a :=
    (4*k-v)/3; 5*v ≤ 15*k + 12*a ∨ 4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k = 19 ∧ v = 65 ∨
    k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

/-- Proof: `Capacity16.IntegerExit.fourth`. -/
def claim_tetra_equality : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → 3 ≤
    k → 41*k ≤ 12*v → Capacity16.Weighted.fours A = Capacity16.Tetra.seven → (24*k ≤ 7*v → let a :=
    (4*k-v)/3; 5*v ≤ 15*k + 12*a ∨ 4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k = 19 ∧ v = 65 ∨
    k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

/-- Proof: `Capacity16.IntegerExit.answer`. -/
def claim_four_forms : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, (∀ {k v : Nat} {A : Finset (Finset
    Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → 0 < k → 41*k ≤ 12*v →
    Heavy16.Certificate.pencils8 ⊆ Capacity16.Weighted.fours A → 5*v ≤ 15*k + 12*((4*k-v)/3)) → (∀
    {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → (∀ s
    ∈ A, 4 ≤ s.card) → Capacity16.Weighted.fours A = Capacity16.Pencil7.pencils7 → ∃ i B u,
    Capacity16.Pencil7.Normal k v i B u ∧ (i = 0 → Capacity16.Pencil7.Branch.Triangle B)) →
    Capacity16.Weighted k v A w → 3 ≤ k → 41*k ≤ 12*v → Heavy16.Certificate.Forms A → (24*k ≤ 7*v →
    let a := (4*k-v)/3; 5*v ≤ 15*k + 12*a ∨ 4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k = 19 ∧
    v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

/-- Proof: `Capacity16.IntegerExit.price_eight`. -/
def claim_eight_geometry : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → 0 <
    k → 41*k ≤ 12*v → Heavy16.Certificate.pencils8 ⊆ Capacity16.Weighted.fours A → 5*v ≤ 15*k +
    12*((4*k-v)/3)

/-- Proof: `Capacity16.IntegerExit.of_forms`. -/
def claim_weighted_forms : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}, Capacity16.Weighted k v A w → 3 ≤
    k → 41*k ≤ 12*v → Heavy16.Certificate.Forms A → (24*k ≤ 7*v → let a := (4*k-v)/3; 5*v ≤ 15*k +
    12*a ∨ 4*v ≤ 13*k + 4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧ ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40
    ∧ v = 137)

/-- Proof: `Heavy16.Certificate.at_book`. -/
def claim_rf_at_book : Prop :=
  ∀ {F : Heavy16.Family} {v : Heavy16.Weight} {x : ℝ} {n : Nat}, Heavy16.Six F v x n → ∃ row e i,
    row ∈ Cov.PreJoin.Book.r6 ∧ Question.legal row ∧ row.length = 6 ∧ i < 1225 ∧
    Cov.PreJoin.Book.t6.find i = some row ∧ Cov.PreJoin.Book.r6[i]? = some row ∧ Prefix16.fixes e ∧
    Prefix16.send e F = Prefix16.fam row ∧ Heavy16.Six (Prefix16.fam row) (fun S => v (S.image
    e.symm)) x n

/-- Proof: `Capacity16.Weighted.unit_data`. -/
def claim_rf_unit_data : Prop :=
  ∀ {k N : Nat} {A : Heavy16.Family} {w : Heavy16.Mask → Nat}, Capacity16.Weighted k N A w → 0 < k →
    (∀ S ∈ A, 0 < (w S : ℝ) / k) ∧ (∀ i ∈ Finset.range 16, (∑ S ∈ A, if i ∈ S then (w S : ℝ) / k
    else 0) ≤ 1) ∧ (∑ S ∈ A, (w S : ℝ) / k) = (N : ℝ) / k ∧ (41 ≤ 12 * (∑ S ∈ A, (w S : ℝ) / k) ↔ 41
    * k ≤ 12 * N)

/-- Proof: `Heavy16.Certificate.reaches_book`. -/
def claim_rf_reaches_book : Prop :=
  ∀ {F : Heavy16.Family} {v : Heavy16.Weight} {x : ℝ} {n : Nat}, Heavy16.Six F v x n →
    Heavy16.Certificate.Reaches (fun fs => fs ∈ Cov.PreJoin.Book.r6) F

/-- Proof: `Heavy16.Certificate.unit_of_suffixes`. -/
def claim_rf_unit_of_suffixes : Prop :=
  Heavy16.Certificate.Suffixes (fun fs => fs ∈ Cov.PreJoin.Book.r6) → ∀ {A : Heavy16.Family} {w :
    Heavy16.Weight}, (∀ S ∈ A, S ⊆ Finset.range 16) → (∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty) → (∀ S ∈
    A, 0 ≤ w S) → (∀ i ∈ Finset.range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1) → 41 ≤ 12 * (∑ S
    ∈ A, w S) → 7 ≤ (Heavy.Global.fours A).card → Heavy16.Certificate.Forms A

/-- Proof: `Heavy16.Certificate.weighted_of_suffixes`. -/
def claim_rf_weighted_of_suffixes : Prop :=
  Heavy16.Certificate.Suffixes (fun fs => fs ∈ Cov.PreJoin.Book.r6) → ∀ {k N : Nat} {A :
    Heavy16.Family} {w : Heavy16.Mask → Nat}, Capacity16.Weighted k N A w → 0 < k → 41 * k ≤ 12 * N
    → 7 ≤ (Heavy.Global.fours A).card → Heavy16.Certificate.Forms A

/-- Proof: `Heavy16.Certificate.unit_forms`. -/
def claim_rf_unit_forms : Prop :=
  ∀ {A : Heavy16.Family} {w : Heavy16.Weight}, (∀ S ∈ A, S ⊆ Finset.range 16) → (∀ S ∈ A, ∀ T ∈ A,
    (S ∩ T).Nonempty) → (∀ S ∈ A, 0 ≤ w S) → (∀ i ∈ Finset.range 16, (∑ S ∈ A, if i ∈ S then w S
    else 0) ≤ 1) → 41 ≤ 12 * (∑ S ∈ A, w S) → 7 ≤ (Heavy.Global.fours A).card →
    Heavy16.Certificate.Forms A

/-- Proof: `Heavy16.Certificate.weighted_forms`. -/
def claim_rf_weighted_forms : Prop :=
  ∀ {k N : Nat} {A : Heavy16.Family} {w : Heavy16.Mask → Nat}, Capacity16.Weighted k N A w → 0 < k →
    41 * k ≤ 12 * N → 7 ≤ (Heavy.Global.fours A).card → Heavy16.Certificate.Forms A

end RefereeStatement
