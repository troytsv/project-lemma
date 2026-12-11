import HalvingExhaust
import Pentagons
import PolakExample

/-!
# Problem 013 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/PhysicalLee.lean` and `formal/PolakExample.lean` for the
finite-set designs, and `formal/HalvingParity.lean` for the `hostOf` family.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Design16.Halving.noHalf0`. -/
def claim_host_00_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 883 1367 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf1`. -/
def claim_host_01_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 1009 1367 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf2`. -/
def claim_host_02_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 883 1371 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf3`. -/
def claim_host_03_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 1009 1371 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf4`. -/
def claim_host_04_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 351 1908 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf5`. -/
def claim_host_05_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 446 1908 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf6`. -/
def claim_host_06_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 351 2008 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf7`. -/
def claim_host_07_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 446 2008 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf8`. -/
def claim_host_08_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 493 4949 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf9`. -/
def claim_host_09_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 499 4949 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf10`. -/
def claim_host_10_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 493 5034 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.noHalf11`. -/
def claim_host_11_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 499 5034 → ¬ (∀ T : Finset (Fin 16),
    T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.chee_no_half`. -/
def claim_host_chee_cannot_be_halved : Prop :=
  ∀ K : Finset (Finset (Fin 16)), K ⊆ Design16.Halving.hostOf 33341 33847 → ¬ (∀ T : Finset (Fin
    16), T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.nonhalving_invariant`. -/
def claim_all_affine_eighty_carriers : Prop :=
  ∀ H K : Finset (Finset (Fin 16)), (∀ B ∈ H, B.image Design16.Halving.turn ∈ H ∧ (∀ i : Fin 4,
    B.image (fun p : Fin 16 => Fin.ofNat 16 (p.val ^^^ (Fin.ofNat 16 (2^i.val)).val)) ∈ H)) → ((∀ B
    ∈ H, (B : Finset (Fin 16)).card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 → (H.filter (fun B =>
    T ⊆ B)).card = 10)) → K ⊆ H → ¬ (∀ T : Finset (Fin 16), T.card = 3 → (K.filter (fun B => T ⊆
    B)).card = 5)

/-- Proof: `Design16.Halving.nonhalving_relabelled`. -/
def claim_all_relabelled_affine_eighty_carriers : Prop :=
  ∀ labels : Equiv.Perm (Fin 16), ∀ H K : Finset (Finset (Fin 16)), Design16.Halving.Invariant
    (H.map labels.finsetCongr.toEmbedding) → ((∀ B ∈ H, (B : Finset (Fin 16)).card = 7) ∧ (∀ T :
    Finset (Fin 16), T.card = 3 → (H.filter (fun B => T ⊆ B)).card = 10)) → K ⊆ H → ¬ (∀ T : Finset
    (Fin 16), T.card = 3 → (K.filter (fun B => T ⊆ B)).card = 5)

/-- Proof: `Design16.Halving.hostIso0`. -/
def claim_affine_host_0_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 883 1367

/-- Proof: `Design16.Halving.hostIso1`. -/
def claim_affine_host_1_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 1009 1367

/-- Proof: `Design16.Halving.hostIso2`. -/
def claim_affine_host_2_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 883 1371

/-- Proof: `Design16.Halving.hostIso3`. -/
def claim_affine_host_3_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 1009 1371

/-- Proof: `Design16.Halving.hostIso4`. -/
def claim_affine_host_4_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 351 1908

/-- Proof: `Design16.Halving.hostIso5`. -/
def claim_affine_host_5_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 446 1908

/-- Proof: `Design16.Halving.hostIso6`. -/
def claim_affine_host_6_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 351 2008

/-- Proof: `Design16.Halving.hostIso7`. -/
def claim_affine_host_7_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 446 2008

/-- Proof: `Design16.Halving.hostIso8`. -/
def claim_affine_host_8_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 493 4949

/-- Proof: `Design16.Halving.hostIso9`. -/
def claim_affine_host_9_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 499 4949

/-- Proof: `Design16.Halving.hostIso10`. -/
def claim_affine_host_10_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 493 5034

/-- Proof: `Design16.Halving.hostIso11`. -/
def claim_affine_host_11_isomorphic : Prop :=
  ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    Design16.Halving.hostOf 499 5034

/-- Proof: `Design16.Halving.invariant_class`. -/
def claim_unique_affine_eighty_host_isomorphism_class : Prop :=
  ∀ H : Finset (Finset (Fin 16)), Design16.Halving.Invariant H → ((∀ B ∈ H, (B : Finset (Fin
    16)).card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 → (H.filter (fun B => T ⊆ B)).card = 10)) →
    ∃ e : Equiv.Perm (Fin 16), (Design16.Halving.hostOf 33341 33847).map e.finsetCongr.toEmbedding =
    H

/-- Proof: `Design16.Halving.published_qualifies`. -/
def claim_published_carrier_qualifies : Prop :=
  let H := Design16.Halving.hostOf 33341 33847; Design16.Halving.Invariant H ∧ ((∀ B ∈ H, (B :
    Finset (Fin 16)).card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 → (H.filter (fun B => T ⊆
    B)).card = 10))

/-- Proof: `Design16.Halving.exact_labelled_count`. -/
def claim_exactly_twelve_labelled_carriers : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 16))), C.card = 12 ∧ ∀ H : Finset (Finset (Fin 16)), H ∈ C ↔
    Design16.Halving.Invariant H ∧ ((∀ B ∈ H, (B : Finset (Fin 16)).card = 7) ∧ (∀ T : Finset (Fin
    16), T.card = 3 → (H.filter (fun B => T ⊆ B)).card = 10))

/-- Proof: `Design16.Bisection.admits_disjoint_relabel`. -/
def claim_disjoint_copy : Prop :=
  ∀ (D : Finset (Finset (Fin 16))), ((∀ B ∈ D, B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 →
    (D.filter (fun B => T ⊆ B)).card = 5)) → ∃ p : Equiv.Perm (Fin 16), ∀ B ∈ D, B.map p.toEmbedding
    ∉ D

/-- Proof: `Design16.Bisection.admits_index_ten_host`. -/
def claim_index_ten_host : Prop :=
  ∀ (D : Finset (Finset (Fin 16))), ((∀ B ∈ D, B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 →
    (D.filter (fun B => T ⊆ B)).card = 5)) → ∃ H : Finset (Finset (Fin 16)), D ⊆ H ∧ (∀ B ∈ H,
    B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 → (H.filter (fun B => T ⊆ B)).card = 10)

/-- Proof: `Design16.Halving.outside_covers_points`. -/
def claim_outside_through_every_point : Prop :=
  ∀ D : Finset (Finset (Fin 16)), ((∀ B ∈ D, (B : Finset (Fin 16)).card = 7) ∧ (∀ t : Finset (Fin
    16), t.card = 3 → (D.filter (fun B => t ⊆ B)).card = 5)) → ∀ x : Fin 16, ∃ B ∈ D, x ∈ B ∧ B ∉
    Design16.Halving.hostOf 33341 33847

/-- Proof: `Design16.Halving.three_outside`. -/
def claim_three_exterior_blocks : Prop :=
  ∀ D : Finset (Finset (Fin 16)), ((∀ B ∈ D, (B : Finset (Fin 16)).card = 7) ∧ (∀ t : Finset (Fin
    16), t.card = 3 → (D.filter (fun B => t ⊆ B)).card = 5)) → 3 ≤ (D \ Design16.Halving.hostOf
    33341 33847).card

/-- Proof: `Design16.Halving.wrong_starter_fails`. -/
def claim_changed_starter_parity : Prop :=
  Design16.Halving.countWithin (Design16.Halving.decode ([19, 67, 515, 2051, 4099, 16387, 32771, 13,
    133, 16389, 32773, 265, 521, 4105, 16393, 32777, 49, 81, 145, 273, 16401, 545, 4129, 2113, 4161,
    385, 4353] : List Design16.Halving.Mask).toFinset) (Design16.Halving.ofMask 33339) % 2 = 1

/-- Proof: `Design16.Halving.wrong_host_differs`. -/
def claim_changed_host_family : Prop :=
  Design16.Halving.hostOf 33339 33847 ≠ Design16.Halving.hostOf 33341 33847

/-- Proof: `Design16.FourthOrder.four_set_bound`. -/
def claim_physical_four_set_multiplicity_at_most_four : Prop :=
  ∀ (D : Finset (Finset (Fin 16))) (Q : Finset (Fin 16)), (∀ B ∈ D, B.card = 7) → (∀ T : Finset (Fin
    16), T.card = 3 → (D.filter (fun B => T ⊆ B)).card = 5) → Q.card = 4 → (D.filter (fun B => Q ⊆
    B)).card ≤ 4

/-- Proof: `Design16.FourthOrder.five_set_count_le_three`. -/
def claim_physical_five_set_cap : Prop :=
  ∀ (F : Finset (Finset (Fin 16))) (W : Finset (Fin 16)), (∀ B ∈ F, B.card = 7) → (∀ T : Finset (Fin
    16), T.card = 3 → (F.filter (fun B => T ⊆ B)).card = 5) → W.card = 5 → (F.filter (fun B => W ⊆
    B)).card ≤ 3

/-- Proof: `Design16.FourthOrder.doubled_six_no_five_overlap`. -/
def claim_doubled_six_has_no_five_overlap : Prop :=
  ∀ (F : Finset (Finset (Fin 16))) (S B : Finset (Fin 16)), (∀ B ∈ F, B.card = 7) → (∀ T : Finset
    (Fin 16), T.card = 3 → (F.filter (fun B => T ⊆ B)).card = 5) → S.card = 6 → (F.filter (fun C =>
    S ⊆ C)).card = 2 → B ∈ F → (S ∩ B).card ≠ 5

/-- Proof: `Design16.FourthOrder.saturated_five_disjoint_extras`. -/
def claim_saturated_five_disjoint_extras : Prop :=
  ∀ (F : Finset (Finset (Fin 16))) (W : Finset (Fin 16)), (∀ B ∈ F, B.card = 7) → (∀ T : Finset (Fin
    16), T.card = 3 → (F.filter (fun B => T ⊆ B)).card = 5) → W.card = 5 → (F.filter (fun B => W ⊆
    B)).card = 3 → ∀ B ∈ F, ∀ C ∈ F, B ≠ C → W ⊆ B → W ⊆ C → Disjoint (B \ W) (C \ W)

/-- Proof: `Design16.FourthOrder.no_four_double_quartet`. -/
def claim_physical_no_quartet_with_four_double_outsiders : Prop :=
  ∀ (F : Finset (Finset (Fin 16))), ((∀ B ∈ F, B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 →
    (F.filter (fun B => T ⊆ B)).card = 5)) → ∀ (Q D : Finset (Fin 16)), Q.card = 4 → D.card = 4 →
    Disjoint Q D → (F.filter (fun B => Q ⊆ B)).card = 4 → (∀ x ∈ D, ((F.filter (fun B => Q ⊆
    B)).filter (fun B => x ∈ B)).card = 2) → False

/-- Proof: `Design16.SixMatching.physical_degree_le_one`. -/
def claim_physical_intersection_six_degree_one : Prop :=
  ∀ (blocks : Finset (Finset (Fin 16))),
   (∀ B, B ∈ blocks → B.card = 7) →
   (∀ T : Finset (Fin 16), T.card = 3 → (blocks.filter (fun B => T ⊆ B)).card = 5) →
   ∀ B : Finset (Fin 16), B ∈ blocks →
     (blocks.filter (fun C => (C ∩ B).card = 6)).card ≤ 1

/-- Proof: `Design16.SixMatching.physical_eighty_good_roots`. -/
def claim_physical_eighty_clean_root_pairs : Prop :=
  ∀ (blocks : Finset (Finset (Fin 16))),
   (∀ B, B ∈ blocks → B.card = 7) →
   (∀ T : Finset (Fin 16), T.card = 3 → (blocks.filter (fun B => T ⊆ B)).card = 5) →
   let isClean := fun pair : Finset (Fin 16) =>
     ∀ a b : Fin 16, ({a,b} : Finset (Fin 16)) = pair →
     ∀ common : Finset (Fin 16), common.card = 6 → Disjoint common pair →
     ¬ (insert a common ∈ blocks ∧ insert b common ∈ blocks)
   80 ≤ (@Finset.filter (Finset (Fin 16)) isClean (Classical.decPred isClean)
     (Finset.powersetCard 2 (Finset.univ : Finset (Fin 16)))).card

/-- Proof: `Design16.FourthOrder.quartet_residual_off_diagonal`. -/
def claim_physical_quartet_residual_off_diagonal : Prop :=
  ∀ (F : Finset (Finset (Fin 16))), ((∀ B ∈ F, B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 →
    (F.filter (fun B => T ⊆ B)).card = 5)) → ∀ (Q : Finset (Fin 16)), Q.card = 4 → ∀ (x y : Fin 16),
    x ∉ Q → y ∉ Q → x ≠ y → let g (j : ℕ) := (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ (B ∩ Q).card =
    j)).card; 2 * g 0 + g 1 = 8 + 2 * g 4 + g 3

/-- Proof: `Design16.FourthOrder.quartet_residual_diagonal`. -/
def claim_physical_quartet_residual_diagonal : Prop :=
  ∀ (F : Finset (Finset (Fin 16))), ((∀ B ∈ F, B.card = 7) ∧ (∀ T : Finset (Fin 16), T.card = 3 →
    (F.filter (fun B => T ⊆ B)).card = 5)) → ∀ (Q : Finset (Fin 16)), Q.card = 4 → ∀ (x : Fin 16), x
    ∉ Q → let g (j : ℕ) := (F.filter (fun B => x ∈ B ∧ x ∈ B ∧ (B ∩ Q).card = j)).card; 2 * g 0 + g
    1 = 14 + 2 * g 4 + g 3

/-- Proof: `Design16.GoodCuts.many`. -/
def claim_abundance : Prop :=
  ∀ (D : Finset (Finset (Fin 16))), ((∀ B ∈ D, B.card = 7) ∧ ∀ T : Finset (Fin 16), T.card = 3 →
    (D.filter (fun B => T ⊆ B)).card = 5) →
  let h := fun (A : Finset (Fin 16)) (i : ℕ) => (D.filter (fun B => (B ∩ A).card = i)).card
  let cuts := ((Finset.univ : Finset (Fin 16)).powersetCard 8).filter (fun A => (h A 0 + h A 7 = 0 ∧
    h A 1 ≤ 1 ∧ h A 6 ≤ 1) ∧ (0 : Fin 16) ∈ A)
  735 ≤ cuts.card

/-- Proof: `Design16.GoodCuts.adjacent`. -/
def claim_exchange : Prop :=
  ∀ (D : Finset (Finset (Fin 16))), ((∀ B ∈ D, B.card = 7) ∧ ∀ T : Finset (Fin 16), T.card = 3 →
    (D.filter (fun B => T ⊆ B)).card = 5) →
  let h := fun (A : Finset (Fin 16)) (i : ℕ) => (D.filter (fun B => (B ∩ A).card = i)).card
  let cuts := ((Finset.univ : Finset (Fin 16)).powersetCard 8).filter (fun A => (h A 0 + h A 7 = 0 ∧
    h A 1 ≤ 1 ∧ h A 6 ≤ 1) ∧ (0 : Fin 16) ∈ A)
  ∃ S ∈ cuts, ∃ T ∈ cuts, S ≠ T ∧ ((S ∩ T).card = 7 ∨ (S ∩ Tᶜ).card = 7)

/-- Proof: `Design16.GoodCuts.adjacent_density`. -/
def claim_exchange_count : Prop :=
  ∀ (D : Finset (Finset (Fin 16))), ((∀ B ∈ D, B.card = 7) ∧ ∀ T : Finset (Fin 16), T.card = 3 →
    (D.filter (fun B => T ⊆ B)).card = 5) →
  let h := fun (A : Finset (Fin 16)) (i : ℕ) => (D.filter (fun B => (B ∩ A).card = i)).card
  let cuts := ((Finset.univ : Finset (Fin 16)).powersetCard 8).filter (fun A => (h A 0 + h A 7 = 0 ∧
    h A 1 ≤ 1 ∧ h A 6 ≤ 1) ∧ (0 : Fin 16) ∈ A)
  400 ≤ (cuts.offDiag.filter (fun p => (p.1 ∩ p.2).card = 7 ∨ (p.1 ∩ p.2ᶜ).card = 7)).card

/-- Proof: `Design16.AdjacentObstruction.physical_profile_impossible`. -/
def claim_physical_adjacent_profile_obstruction : Prop :=
  ∀ (D : Finset (Finset (Fin 16))),
   ((∀ B ∈ D, B.card = 7) ∧
    ∀ T : Finset (Fin 16), T.card = 3 → (D.filter fun B => T ⊆ B).card = 5) →
   ∀ (K : Finset (Fin 16)), K.card = 7 → ∀ (x y : Fin 16), x ∉ K → y ∉ K →
   (∀ B ∈ D, let j := (B ∩ K).card
     if x ∈ B ∧ y ∈ B then j = 1 ∨ j = 4 else
     if x ∈ B ∨ y ∈ B then j = 3 else j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) →
   (D.filter (fun B => x ∉ B ∧ y ∉ B ∧ (B ∩ K).card = 3)).card = 3 →
   (D.filter (fun B => x ∉ B ∧ y ∉ B ∧ (B ∩ K).card = 4)).card = 3 →
   (D.filter (fun B => x ∉ B ∧ y ∉ B ∧ (B ∩ K).card = 5)).card = 9 → False

/-- Proof: `Design16.IdealDerived.physical_ideal_intersections`. -/
def claim_physical_ideal_intersections : Prop :=
  ∀ (E : Finset (Finset (Fin 15))),
        (∀ C ∈ E, C.card = 6) →
        (∀ P : Finset (Fin 15), P.card = 2 →
          (E.filter (fun C => P ⊆ C)).card = 5) →
        (∀ T : Finset (Fin 15), T.card = 3 →
          (E.filter (fun C => T ⊆ C)).card = 1 ∨ (E.filter (fun C => T ⊆ C)).card = 2) →
        ∀ C ∈ E, (∀ D ∈ E, D ≠ C →
          (C ∩ D).card = 0 ∨ (C ∩ D).card = 2 ∨ (C ∩ D).card = 3) ∧
          (E.filter (fun D => Disjoint C D)).card = 2

/-- Proof: `Design16.LeePentagons.physical_pentagons`. -/
def claim_physical_disjointness_pentagons : Prop :=
  ∀ (E : Finset (Finset (Fin 15))) (six : ∀ B, B ∈ E → B.card = 6),
      (∀ P : Finset (Fin 15), P.card = 2 → (E.filter (fun B => P ⊆ B)).card = 5) →
      (∀ T : Finset (Fin 15), T.card = 3 →
        (E.filter (fun B => T ⊆ B)).card = 1 ∨ (E.filter (fun B => T ⊆ B)).card = 2) →
      ∀ C : (Design16.LeePentagons.disjointnessGraph E six).ConnectedComponent, C.supp.ncard = 5

/-- Proof: `Design16.PhysicalLee.balanced_to_lee_code`. -/
def claim_balanced_to_lee_code : Prop :=
  ∀ (family : Finset (Finset (Fin 15))),
    (∀ B ∈ family, B.card = 6) →
    (∀ T : Finset (Fin 15), T.card = 2 → (family.filter (fun B => T ⊆ B)).card = 5) →
    (∀ T : Finset (Fin 15), T.card = 3 →
        (family.filter (fun B => T ⊆ B)).card = 1 ∨
        (family.filter (fun B => T ⊆ B)).card = 2) →
    ∃ code : Fin 15 → Fin 7 → Fin 5, Function.Injective code ∧
        family = (Finset.univ : Finset (Fin 7 × Fin 5)).image
          (fun q => Finset.univ.filter (fun x => code x q.1 = q.2 ∨ code x q.1 = q.2+1)) ∧
        ∀ x y : Fin 15, x ≠ y →
          Finset.sum (Finset.univ : Finset (Fin 7))
            (fun d => min (code x d-code y d).val (code y d-code x d).val) = 9

/-- Proof: `Design16.PolakExample.order_seven`. -/
def claim_model_shift_period_seven : Prop :=
  (∀ x : Fin 15, ((Design16.PolakExample.shift : Fin 15 → Fin 15)^[7]) x = x) ∧
    Design16.PolakExample.shift 0 = 1

/-- Proof: `Design16.PolakExample.preserves_blocks`. -/
def claim_model_shift_preserves_six_sets : Prop :=
  (Design16.PolakExample.blocks.image (fun B => B.map Design16.PolakExample.shift.toEmbedding)) =
    Design16.PolakExample.blocks

/-- Proof: `Design16.Unbalanced.physical_unbalanced_witness`. -/
def claim_physical_rational_unbalanced_point_star : Prop :=
  ∃ (support : Finset (Finset (Fin 16))) (mass : Finset (Fin 16) → Rat),
    (∀ B ∈ support, B.card = 7 ∧ 0 < mass B ∧ mass B ≤ 1) ∧
    (∀ T : Finset (Fin 16), T.card = 3 →
      Finset.sum (support.filter (fun B => T ⊆ B)) mass = 5) ∧
    (support.filter (fun B => (15 : Fin 16) ∈ B)).card = 35 ∧
    (∀ B ∈ support.filter (fun B => (15 : Fin 16) ∈ B), mass B = 1) ∧
    (∃ T : Finset (Fin 16), T.card = 3 ∧ (15 : Fin 16) ∉ T ∧
      3 ≤ ((support.filter (fun B => (15 : Fin 16) ∈ B)).filter (fun B => T ⊆ B)).card)

/-- Proof: `Design16.FourthOrder.block_intersection_le_five`. -/
def claim_physical_intersection_at_most_five : Prop :=
  ∀ (blocks : Finset (Finset (Fin 16))) (first second : Finset (Fin 16)), (∀ b ∈ blocks, b.card = 7)
    → (∀ triple : Finset (Fin 16), triple.card = 3 → (blocks.filter fun b => triple ⊆ b).card = 5) →
    first ∈ blocks → second ∈ blocks → first ≠ second → (first ∩ second).card ≤ 5

/-- Proof: `Design16.FourthOrder.deleting_three_points_injective`. -/
def claim_physical_three_point_projection_injective : Prop :=
  ∀ (blocks : Finset (Finset (Fin 16))) (deleted first second : Finset (Fin 16)), (∀ b ∈ blocks,
    b.card = 7) → (∀ triple : Finset (Fin 16), triple.card = 3 → (blocks.filter fun b => triple ⊆
    b).card = 5) → deleted.card ≤ 3 → first ∈ blocks → second ∈ blocks → first \ deleted = second \
    deleted → first = second

/-- Proof: `Design16.PentadPilot.pentad_multiplicity_le_two`. -/
def claim_physical_pentad_multiplicity_at_most_two : Prop :=
  ∀ (blocks : Finset (Finset (Fin 16))),
    (∀ b ∈ blocks, b.card = 7) →
    (∀ triple : Finset (Fin 16), triple.card = 3 → (blocks.filter (fun b => triple ⊆ b)).card = 5) →
    ∀ pentad : Finset (Fin 16), pentad.card = 5 → (blocks.filter (fun b => pentad ⊆ b)).card ≤ 2

end RefereeStatement
