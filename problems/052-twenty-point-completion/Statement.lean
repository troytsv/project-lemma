import SharpClient

/-!
# Problem 052 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `ReadShort.actual_row`. -/
def claim_recover : Prop :=
  ∀ C : Finset (Finset (Fin 20)), C.card = 39 →
    (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) →
    let A := (Finset.univ : Finset (Fin 20)).filter
      (fun x => (C.filter (fun B => x ∈ B)).card = 11)
    A.card = 6 ∧ A ∉ C ∧ (insert A C).card = 40 ∧
      (∀ B ∈ insert A C, B.card = 6) ∧
      (∀ B ∈ insert A C, ∀ D ∈ insert A C, B ≠ D → (B ∩ D).card ≤ 2)

/-- Proof: `ReadShort.unique_row`. -/
def claim_one_row : Prop :=
  ∀ C : Finset (Finset (Fin 20)), C.card = 39 →
    (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) →
    ∃! A : Finset (Fin 20), A ∉ C ∧ (∀ B ∈ insert A C, B.card = 6) ∧
      (∀ B ∈ insert A C, ∀ D ∈ insert A C, B ≠ D → (B ∩ D).card ≤ 2)

/-- Proof: `ReadShort.result`. -/
def claim_one_family : Prop :=
  ∀ C : Finset (Finset (Fin 20)), C.card = 39 →
    (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) →
    ∃! D : Finset (Finset (Fin 20)), C ⊆ D ∧ D.card = 40 ∧
      (∀ B ∈ D, B.card = 6) ∧ (∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2)

/-- Proof: `ReadSharp.result`. -/
def claim_maximal : Prop :=
  ∃ C : Finset (Finset (Fin 20)), C.card = 38 ∧
    (∀ B ∈ C, B.card = 6) ∧ (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) ∧
    ∀ D : Finset (Fin 20), D ∉ C →
      ¬ ((∀ B ∈ insert D C, B.card = 6) ∧
         (∀ B ∈ insert D C, ∀ A ∈ insert D C, B ≠ A → (B ∩ A).card ≤ 2))

/-- Proof: `ReadSharp.next_size`. -/
def claim_no_maximal : Prop :=
  ¬ (∃ C : Finset (Finset (Fin 20)), C.card = 39 ∧
    (∀ B ∈ C, B.card = 6) ∧ (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) ∧
    ∀ D : Finset (Fin 20), D ∉ C →
      ¬ ((∀ B ∈ insert D C, B.card = 6) ∧
         (∀ B ∈ insert D C, ∀ A ∈ insert D C, B ≠ A → (B ∩ A).card ≤ 2)))

/-- Proof: `ReadTwenty.bound`. -/
def claim_bound : Prop :=
  ∀ C : Finset (Finset (Fin 20)), (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) → C.card ≤ 40

/-- Proof: `ReadTwenty.meetings`. -/
def claim_even : Prop :=
  ∀ C : Finset (Finset (Fin 20)), C.card = 40 → (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) →
    ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card % 2 = 0

/-- Proof: `ReadTwenty.counterexample`. -/
def claim_inequivalent : Prop :=
  ∃ C D : Finset (Finset (Fin 20)),
    (C.card = 40 ∧ (∀ B ∈ C, B.card = 6) ∧
      (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2)) ∧
    (D.card = 40 ∧ (∀ B ∈ D, B.card = 6) ∧
      (∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2)) ∧
    ¬ ∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20), B ∈ C ↔ B.image e ∈ D

/-- Proof: `ReadTwenty.plain`. -/
def claim_plain : Prop :=
  Twenty.plainCode.card = 40 ∧
    (∀ B ∈ Twenty.plainCode, B.card = 6) ∧
    (∀ B ∈ Twenty.plainCode, ∀ D ∈ Twenty.plainCode, B ≠ D → (B ∩ D).card ≤ 2)

/-- Proof: `ReadTwenty.mixed`. -/
def claim_mixed : Prop :=
  Twenty.mixedCode.card = 40 ∧
    (∀ B ∈ Twenty.mixedCode, B.card = 6) ∧
    (∀ B ∈ Twenty.mixedCode, ∀ D ∈ Twenty.mixedCode, B ≠ D → (B ∩ D).card ≤ 2)

/-- Proof: `ReadTwenty.parity`. -/
def claim_witnesses : Prop :=
  (∃ T : Finset (Fin 20), T.card % 2 = 1 ∧
    ∀ B ∈ Twenty.plainCode, (B ∩ T).card % 2 = 0) ∧
  (∃ F : Finset (Finset (Fin 20)), F ⊆ Twenty.mixedCode ∧
    ∀ i : Fin 20, (F.filter (fun B => i ∈ B)).card % 2 = 1)

/-- Proof: `ReadTwenty.no_renaming`. -/
def claim_no_renaming : Prop :=
  ¬ ∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20),
    B ∈ Twenty.mixedCode ↔ B.image e ∈ Twenty.plainCode

/-- Proof: `ReadTwenty.result`. -/
def claim_verdict : Prop :=
  (∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20),
    B ∈ Twenty.mixedCode ↔ B.image e ∈ Twenty.plainCode) ↔ false = true

/-- Proof: `ReadAgreement.limit`. -/
def claim_common_limit : Prop :=
  ∀ C D : Finset (Finset (Fin 20)), C.card = 40 → D.card = 40 →
    (∀ B ∈ C, B.card = 6) → (∀ B ∈ D, B.card = 6) →
    (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) →
    (∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2) →
    C ≠ D → (C ∩ D).card ≤ 36

/-- Proof: `ReadAgreement.example_pair`. -/
def claim_common_pair : Prop :=
  (Twenty.mixedCode ∩ Twenty.plainCode).card = 36

/-- Proof: `ReadSharp.both`. -/
def claim_joint : Prop :=
  ReadSharp.Verdict 38 ∧ ¬ ReadSharp.Verdict 39 ∧
    ReadShort.Verdict 39 ∧ ReadTwenty.Verdict false

/-- Proof: `Twenty.link`. -/
def claim_link : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ x : Fin 20,
    (Twenty.through C x).card ≤ 12 ∧
    ((Twenty.through C x).card = 12 → ∀ B ∈ Twenty.through C x,
      ∀ D ∈ (Twenty.through C x).erase B, (B ∩ D).card = 2)

/-- Proof: `Twenty.pair_bound`. -/
def claim_pair_bound : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ x : Fin 20,
    ∀ y ∈ Twenty.other x, (Twenty.through (Twenty.through C x) y).card ≤ 4

/-- Proof: `Twenty.short_link`. -/
def claim_short_link : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ {z : Fin 20},
    (∀ B ∈ C, z ∉ B) → ∀ x : Fin 20, z ≠ x → (Twenty.through C x).card ≤ 9

/-- Proof: `Twenty.deletion_bound`. -/
def claim_deletion : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ z : Fin 20,
    (C.filter (fun B => z ∉ B)).card ≤ 28

/-- Proof: `Twenty.degree_range`. -/
def claim_range : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 → ∀ x : Fin 20,
    11 ≤ (Twenty.through C x).card ∧ (Twenty.through C x).card ≤ 12

/-- Proof: `Twenty.deficient_card`. -/
def claim_low_card : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 → (Twenty.deficient C).card = 6

/-- Proof: `Twenty.full_filter_card`. -/
def claim_full_card : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    ((Finset.univ : Twenty.Row).filter (fun x => (Twenty.through C x).card = 12)).card = 14

/-- Proof: `Twenty.star_full`. -/
def claim_star : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ x ∈ Twenty.fullPts C, Twenty.Star C x

/-- Proof: `Twenty.low_highs`. -/
def claim_low_high : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Near C →
    ∀ x ∈ Twenty.lows C, (Twenty.highs C x ∩ Twenty.fullPts C).card ≤ 2

/-- Proof: `Twenty.common_group`. -/
def claim_common : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → ∀ {x y : Fin 20},
    Twenty.Star C x → Twenty.Star C y → y ∈ Twenty.highs C x →
    Twenty.groupAt C y = Twenty.groupAt C x

/-- Proof: `Twenty.avoid_quartet`. -/
def claim_avoid : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Near C → (∀ x ∈ Twenty.fullPts C, Twenty.Star C x) →
    ∀ {S : Twenty.Row}, Twenty.Quartet C S → ∀ {B : Twenty.Row}, B ∈ C →
    Disjoint S B → (Twenty.lows C ∩ B).card = 2

/-- Proof: `Twenty.missing_fits`. -/
def claim_fit : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Near C → ∀ B ∈ C, (Twenty.lows C ∩ B).card ≤ 2

/-- Proof: `Twenty.only_addition`. -/
def claim_only_addition : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    ∀ {A : Twenty.Row}, A ∉ C → Twenty.Packing (insert A C) → A = Twenty.deficient C

/-- Proof: `Twenty.unique_extension_iff`. -/
def claim_iff : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    ((∃! D : Twenty.Family, C ⊆ D ∧ Twenty.Opt D) ↔
      ∀ B ∈ C, (Twenty.deficient C ∩ B).card ≤ 2)

/-- Proof: `Twenty.near_of_packing`. -/
def claim_near : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 → Twenty.Near C

/-- Proof: `Twenty.fortieth`. -/
def claim_insert : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    (Twenty.lows C).card = 6 ∧ Twenty.lows C ∉ C ∧ Twenty.Opt (insert (Twenty.lows C) C)

/-- Proof: `Twenty.just_one`. -/
def claim_unique_extend : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    ∃! A : Twenty.Row, A ∉ C ∧ Twenty.Packing (insert A C)

/-- Proof: `Twenty.unique_forty`. -/
def claim_unique_complete : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card = 39 →
    ∃! D : Twenty.Family, C ⊆ D ∧ Twenty.Opt D

/-- Proof: `Twenty.upper`. -/
def claim_optimum : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Packing C → C.card ≤ 40

/-- Proof: `Twenty.even_meet`. -/
def claim_even_meet : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Opt C → ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card % 2 = 0

/-- Proof: `Twenty.opt_degree`. -/
def claim_full_degree : Prop :=
  ∀ {C : Twenty.Family}, Twenty.Opt C → ∀ x : Fin 20, (Twenty.through C x).card = 12

/-- Proof: `Twenty.common_lower`. -/
def claim_common_lower : Prop :=
  36 ≤ (Twenty.mixedCode ∩ Twenty.plainCode).card

/-- Proof: `Twenty.common_bound`. -/
def claim_common_bound : Prop :=
  ∀ {C D : Twenty.Family}, Twenty.Opt C → Twenty.Opt D → C ≠ D → (C ∩ D).card ≤ 36

/-- Proof: `Twenty.agreement`. -/
def claim_agreement : Prop :=
  (Twenty.mixedCode ∩ Twenty.plainCode).card = 36

/-- Proof: `Twenty.separate`. -/
def claim_separate : Prop :=
  ∀ {C D : Twenty.Family}, Twenty.AllSum C → Twenty.HasOddTest D → ¬ Twenty.Relabel C D

/-- Proof: `Twenty.plain_opt`. -/
def claim_plain_opt : Prop :=
  Twenty.plainCode.card = 40 ∧ Twenty.Packing Twenty.plainCode

/-- Proof: `Twenty.mixed_opt`. -/
def claim_mixed_opt : Prop :=
  Twenty.mixedCode.card = 40 ∧ Twenty.Packing Twenty.mixedCode

/-- Proof: `Twenty.plain_test`. -/
def claim_test : Prop :=
  ∃ T : Twenty.Row, T.card % 2 = 1 ∧ ∀ B ∈ Twenty.plainCode, (B ∩ T).card % 2 = 0

/-- Proof: `Twenty.mixed_sum`. -/
def claim_mixed_sum : Prop :=
  ∃ F : Twenty.Family, F ⊆ Twenty.mixedCode ∧ ∀ i : Fin 20,
    (F.filter (fun B => i ∈ B)).card % 2 = 1

/-- Proof: `Twenty.blocked_size`. -/
def claim_blocked_size : Prop :=
  Twenty.blocked.card = 38

/-- Proof: `Twenty.blocked_packing`. -/
def claim_blocked_packing : Prop :=
  (∀ B ∈ Twenty.blocked, B.card = 6) ∧
    (∀ B ∈ Twenty.blocked, ∀ D ∈ Twenty.blocked, B ≠ D → (B ∩ D).card ≤ 2)

/-- Proof: `Twenty.blocked_last`. -/
def claim_blocked_last : Prop :=
  ∀ D : Finset (Fin 20), D ∉ Twenty.blocked →
    ¬ ((∀ B ∈ insert D Twenty.blocked, B.card = 6) ∧
       (∀ B ∈ insert D Twenty.blocked, ∀ A ∈ insert D Twenty.blocked, B ≠ A → (B ∩ A).card ≤ 2))

end RefereeStatement
