import NearDesign
import TripleDeck
import Physical
import CyclicSpec
import SetIncidence
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Problem 012 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Physical.lean` and `formal/CyclicSpec.lean` for the
incidence model. `formal/NearDesign.lean` records the finite witness as bitmasks.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `NearDesign13.distinctBlocks`. -/
def claim_simple_family : Prop :=
  NearDesign13.blocks.length = 286 ∧ NearDesign13.blocks.Nodup

/-- Proof: `NearDesign13.sixPoints`. -/
def claim_six_points : Prop :=
  NearDesign13.blocks.all (fun b => b < 2^13 && ((List.range 13).countP b.testBit == 6)) = true

/-- Proof: `NearDesign13.tripleCounts`. -/
def claim_triple_incidence : Prop :=
  (NearDesign13.subsets 13 3).all (fun q => NearDesign13.blocks.countP (fun b => b &&& q == q) ==
    20) = true

/-- Proof: `NearDesign13.quadHistogram`. -/
def claim_four_set_incidence : Prop :=
  let xs := (NearDesign13.subsets 13 4).map (fun q => NearDesign13.blocks.countP (fun b => b &&& q
    == q)); (xs.count 5, xs.count 6, xs.count 7, xs.length) = (39, 637, 39, 715)

/-- Proof: `Design13.TripleDeck.checkPairSums`. -/
def claim_modular_pair_sums : Prop :=
  Design13.TripleDeck.audit = true

/-- Proof: `Design13.physical_exclusion`. -/
def claim_single_five_cycle_excluded : Prop :=
  ∀ B : Fin 8192 → Bool, (∀ q : Nat, q < 8192 → ((List.range 13).filter q.testBit).length = 4 →
    ((Design13.completions q).map (fun s => (B (Design13.pointSet s)).toNat)).sum = 6) → (∀ q : Fin
    8192, B (Design13.pointSet (q.val / 32 * 32 + q.val % 16 * 2 + q.val % 32 / 16)) = B q) → False

/-- Proof: `Design13.finite_point_exclusion`. -/
def claim_arbitrary_single_five_cycle : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X], Fintype.card X = 13 → ∀ D : Finset (Finset X), ((∀ B ∈
    D, B.card = 6) ∧ (∀ Q : Finset X, Q.card = 4 → (D.filter (fun B => Q ⊆ B)).card = 6)) → ∀ σ :
    Equiv.Perm X, σ.IsCycle → σ.support.card = 5 → (∀ B : Finset X, B.map σ.toEmbedding ∈ D ↔ B ∈ D)
    → False

/-- Proof: `Design13.Cyclic.physical_gap`. -/
def claim_physical_cyclic_error_gap : Prop :=
  Design13.CyclicSpec.gap

/-- Proof: `Design13.Cyclic.sharp_physical`. -/
def claim_sharp_positive_cyclic_error : Prop :=
  Design13.CyclicSpec.sharp

/-- Proof: `Design13.Links.disjoint_plus_containing`. -/
def claim_five_set_block_count : Prop :=
  ∀ D : Finset (Finset (Fin 13)), Design13.IsFourBlockDesign D → ∀ C : Finset (Fin 13), C.card = 5 →
    (D.filter (fun B => Disjoint C B)).card + (D.filter (fun B => C ⊆ B)).card = 6

/-- Proof: `Design13.Links.six_meeting_rows`. -/
def claim_six_four_sets_hitting_five_set : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X], Fintype.card X = 13 → ∀ D : Finset (Finset X), ((∀ B ∈
    D, B.card = 6) ∧ (∀ Q : Finset X, Q.card = 4 → (D.filter (fun B => Q ⊆ B)).card = 6)) → ∀ C :
    Finset X, C.card = 5 → 6 ≤ (((Finset.univ : Finset X).powersetCard 4).filter (fun Q => Disjoint
    C Q ∧ ∀ B ∈ D, Q ⊆ B → ¬ Disjoint C B)).card

/-- Proof: `Design13.Links.eight_sharp`. -/
def claim_sharp_eight_point_bound : Prop :=
  ∃ D : Finset (Finset (Fin 8)), (∀ B ∈ D, B.card = 6) ∧ D.card = 6 ∧ (((Finset.univ : Finset (Fin
    8)).powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B)).card = 6

/-- Proof: `Design13.HostParity.even_physical_hosts`. -/
def claim_even_physical_hosts : Prop :=
  ∀ pick : Nat → Bool, (∀ q ∈ Design13.CyclicSpec.pointSubsets 4, (Design13.CyclicSpec.blocks
    pick).countP (fun b => q &&& b == q) = 6) → ((Design13.CyclicSpec.blocks pick).countP (fun b :
    Nat => ([63, 95, 119, 175, 219, 221, 235, 237, 243, 245, 311, 317, 335, 347, 359, 363, 371, 377,
    399, 407, 411, 413, 427, 429, 437, 455, 485, 497, 571, 573, 591, 605, 615, 627, 629, 663, 667,
    679, 683, 697, 717, 723, 729, 741, 745, 797, 811, 813, 819, 839, 853, 857, 869, 873, 915, 969,
    1175, 1181, 1191, 1203, 1205, 1235, 1323, 1333, 1357, 1365] : List Nat).contains ((List.range
    13).map (Design13.CyclicSpec.rot b) |>.foldl min b))) % 2 = 0 ∧ ((Design13.CyclicSpec.blocks
    pick).countP (fun b : Nat => ([111, 123, 125, 159, 183, 187, 189, 207, 215, 231, 249, 287, 303,
    315, 343, 349, 365, 373, 423, 435, 441, 459, 461, 467, 469, 473, 483, 489, 559, 567, 599, 603,
    619, 621, 633, 655, 669, 685, 691, 693, 711, 715, 725, 739, 795, 807, 821, 825, 843, 845, 851,
    917, 921, 933, 937, 1179, 1195, 1197, 1227, 1229, 1237, 1253, 1325, 1331, 1355, 1363] : List
    Nat).contains ((List.range 13).map (Design13.CyclicSpec.rot b) |>.foldl min b))) % 2 = 0

/-- Proof: `Design13.HostParity.even_cyclic_hosts`. -/
def claim_even_cyclic_hosts : Prop :=
  ∀ pick : Nat → Bool, Design13.CyclicSpec.translationClosed pick → (∀ q ∈
    Design13.CyclicSpec.pointSubsets 4, (Design13.CyclicSpec.blocks pick).countP (fun b => q &&& b
    == q) = 6) → (((Design13.TripleDeck.representatives 6).filter pick).countP (fun b : Nat => ([63,
    95, 119, 175, 219, 221, 235, 237, 243, 245, 311, 317, 335, 347, 359, 363, 371, 377, 399, 407,
    411, 413, 427, 429, 437, 455, 485, 497, 571, 573, 591, 605, 615, 627, 629, 663, 667, 679, 683,
    697, 717, 723, 729, 741, 745, 797, 811, 813, 819, 839, 853, 857, 869, 873, 915, 969, 1175, 1181,
    1191, 1203, 1205, 1235, 1323, 1333, 1357, 1365] : List Nat).contains ((List.range 13).map
    (Design13.CyclicSpec.rot b) |>.foldl min b))) % 2 = 0 ∧ (((Design13.TripleDeck.representatives
    6).filter pick).countP (fun b : Nat => ([111, 123, 125, 159, 183, 187, 189, 207, 215, 231, 249,
    287, 303, 315, 343, 349, 365, 373, 423, 435, 441, 459, 461, 467, 469, 473, 483, 489, 559, 567,
    599, 603, 619, 621, 633, 655, 669, 685, 691, 693, 711, 715, 725, 739, 795, 807, 821, 825, 843,
    845, 851, 917, 921, 933, 937, 1179, 1195, 1197, 1227, 1229, 1237, 1253, 1325, 1331, 1355, 1363]
    : List Nat).contains ((List.range 13).map (Design13.CyclicSpec.rot b) |>.foldl min b))) % 2 = 0

end RefereeStatement
