import WatsonResults

/-!
# Problem 044 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `WatsonRect.binary`. -/
def claim_entries : Prop :=
  ∀ (a : Fin 5) (e : Fin 6), WatsonRect.M a e = 0 ∨ WatsonRect.M a e = 1

/-- Proof: `WatsonClient.all_entries`. -/
def claim_masks : Prop :=
  WatsonRect.M = WatsonClient.printed

/-- Proof: `WatsonRect.Partition.factors`. -/
def claim_conversion : Prop :=
  ∀ {k m : Nat}, WatsonRect.Partition k m → WatsonRect.Factors k m

/-- Proof: `WatsonRect.fourth`. -/
def claim_partition_four : Prop :=
  ∃ (L : (Fin 4 → Fin 5) → Fin 609 → Prop) (R : Fin 609 → (Fin 4 → Fin 6) → Prop),
    (∀ x y j, L x j → R j y → ∀ i, WatsonRect.M (x i) (y i) = 1) ∧
    ∀ x y, (∀ i, WatsonRect.M (x i) (y i) = 1) →
      ∃ j, L x j ∧ R j y ∧ ∀ t, L x t → R t y → t = j

/-- Proof: `WatsonRect.fourth_factors`. -/
def claim_product_four : Prop :=
  ∃ (A : (Fin 4 → Fin 5) → Fin 609 → Bool) (B : Fin 609 → (Fin 4 → Fin 6) → Bool),
    ∀ x y, ((List.finRange 609).map (fun i => (A x i).toNat * (B i y).toNat)).sum =
      ((List.finRange 4).map (fun j => WatsonRect.M (x j) (y j))).prod

/-- Proof: `WatsonRect.from_four`. -/
def claim_partition_bound : Prop :=
  ∀ k : Nat, 4 ≤ k →
    WatsonRect.Partition k (609 * 5^(k-4)) ∧ 609 * 5^(k-4) < 5^k

/-- Proof: `WatsonRect.factors_from_four`. -/
def claim_product_bound : Prop :=
  ∀ k : Nat, 4 ≤ k →
    WatsonRect.Factors k (609 * 5^(k-4)) ∧ 609 * 5^(k-4) < 5^k

/-- Proof: `WatsonClient.fourth`. -/
def claim_masks_four : Prop :=
  WatsonClient.ProductClaim 4 609

/-- Proof: `WatsonClient.higher`. -/
def claim_masks_bound : Prop :=
  ∀ k : Nat, 4 ≤ k →
    WatsonClient.ProductClaim k (609 * 5^(k-4)) ∧ 609 * 5^(k-4) < 5^k

/-- Proof: `WatsonClient.reversal`. -/
def claim_orientation : Prop :=
  let row : Fin 4 → Fin 5 := fun i =>
    (match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 1)
  let forward : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
  let backward : Fin 4 → Fin 6 := fun i => ⟨3 - i.val, by omega⟩
  WatsonRect.Lit row forward ∧ ¬ WatsonRect.Lit row backward

/-- Proof: `WatsonClient.boundary`. -/
def claim_boundary : Prop :=
  (609 * 5^0 < 5^4) ∧ (609 * 5^1 = 3045) ∧ (3045 < 5^5) ∧
    ¬ (609 * 5^((3 : Nat) - 4) < 5^3)

/-- Proof: `WatsonStars.safe`. -/
def claim_star_safety : Prop :=
  ∀ a b w : Fin 4 → Fin 4,
    (∀ p i : Fin 4, (if i = p then (4 : Fin 5) else (w i).castSucc) = 4 ∨
      (if i = p then (4 : Fin 5) else (w i).castSucc) = (a i).castSucc ∨
      (if i = p then (4 : Fin 5) else (w i).castSucc) = (b i).castSucc) ↔
    (∀ i, w i = a i ∨ w i = b i)

/-- Proof: `WatsonStars.bound`. -/
def claim_star_bound : Prop :=
  ∀ D : List (Fin 4 → Fin 4), D.Nodup →
    (∀ a b : Fin 4 → Fin 4, (∀ i, a i ≠ b i) →
      ∃ hit : (Fin 4 → Fin 4) → Prop,
        (∀ w, hit w → (∀ i, w i = a i ∨ w i = b i) ∧ w ∉ D) ∧
        ∀ x y : Fin 4 → Fin 4, (∀ i, x i = a i ∨ x i = b i) →
          (∀ i, y i = a i ∨ y i = b i) →
          (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) → (hit x ↔ ¬hit y)) → D.length ≤ 16

/-- Proof: `WatsonStars.attained`. -/
def claim_star_attainment : Prop :=
  ∃ D : List (Fin 4 → Fin 4), D.Nodup ∧
    (∀ a b : Fin 4 → Fin 4, (∀ i, a i ≠ b i) →
      ∃ hit : (Fin 4 → Fin 4) → Prop,
        (∀ w, hit w → (∀ i, w i = a i ∨ w i = b i) ∧ w ∉ D) ∧
        ∀ x y : Fin 4 → Fin 4, (∀ i, x i = a i ∨ x i = b i) →
          (∀ i, y i = a i ∨ y i = b i) →
          (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) → (hit x ↔ ¬hit y)) ∧ D.length = 16

/-- Proof: `WatsonOdd.eight`. -/
def claim_odd_eight : Prop :=
  let excluded : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,0,0,0), (0,0,3,3), (0,3,0,3), (0,3,3,0),
     (3,0,0,3), (3,0,3,0), (3,3,0,0), (3,3,3,3)]
  excluded.Nodup ∧ excluded.length = 8 ∧
    ∀ w : Fin 4 → Fin 4, (w 0, w 1, w 2, w 3) ∈ excluded ↔
      ¬∃ l u : Fin 4 → Fin 4, (∀ i, l i < u i) ∧ (∀ i, w i = l i ∨ w i = u i) ∧
        (((w 0 == u 0) ^^ (w 1 == u 1)) ^^ ((w 2 == u 2) ^^ (w 3 == u 3))) = true

/-- Proof: `WatsonTensor.product`. -/
def claim_tensor : Prop :=
  ∀ {k l m n : Nat}, WatsonRect.Partition k m → WatsonRect.Partition l n →
    WatsonRect.Partition (k + l) (m * n)

/-- Proof: `WatsonTensor.grouped`. -/
def claim_groups : Prop :=
  ∀ q r : Nat, WatsonRect.Partition (4*q+r) (609^q * 5^r)

/-- Proof: `WatsonTensor.grouped_factors`. -/
def claim_group_products : Prop :=
  ∀ q r : Nat, WatsonRect.Factors (4*q+r) (609^q * 5^r)

/-- Proof: `WatsonResults.fromFactors`. -/
def claim_backward : Prop :=
  ∀ {k m : Nat}, WatsonRect.Factors k m → WatsonRect.Partition k m

/-- Proof: `WatsonResults.equivalence`. -/
def claim_equivalence : Prop :=
  ∀ k m : Nat, WatsonRect.Partition k m ↔ WatsonRect.Factors k m

/-- Proof: `WatsonTagged.bound`. -/
def claim_tag_bound : Prop :=
  ∀ {k n : Nat} (w : Fin n → WatsonTagged.Word k) (b : Fin n → Bool),
    (∀ i j, w i = w j → i = j) →
    (∀ i j, (-1 : Int) ^ WatsonTagged.distance (w i) (w j) =
      WatsonTagged.sign (b i) * WatsonTagged.sign (b j)) → n ≤ 2 ^ k

/-- Proof: `WatsonTagged.extremeSigns`. -/
def claim_tag_extremes : Prop :=
  ∀ {k : Nat} {x y : WatsonTagged.Word k},
    WatsonTagged.Extreme x → WatsonTagged.Extreme y →
    (-1 : Int) ^ WatsonTagged.distance x y =
      WatsonTagged.sign (WatsonTagged.oddThrees x) * WatsonTagged.sign (WatsonTagged.oddThrees y)

/-- Proof: `WatsonTagged.sharp`. -/
def claim_tag_sharp : Prop :=
  ∀ k : Nat, ∃ v : Fin (2 ^ k) → WatsonTagged.Word k,
    (∀ i j, v i = v j → i = j) ∧ (∀ x, WatsonTagged.Extreme x ↔ ∃ i, v i = x) ∧
    ∀ i j, (-1 : Int) ^ WatsonTagged.distance (v i) (v j) =
      WatsonTagged.sign (WatsonTagged.oddThrees (v i)) * WatsonTagged.sign (WatsonTagged.oddThrees
    (v j))

/-- Proof: `WatsonBoxes.endpoints`. -/
def claim_edge_endpoints : Prop :=
  ∀ e : Fin 6, ∃ l h : Fin 4, l < h ∧
    ∀ a : Fin 4, WatsonRect.M (Fin.castSucc a) e = 1 ↔ a = l ∨ a = h

/-- Proof: `WatsonBoxes.shared`. -/
def claim_common_box : Prop :=
  ∀ {k : Nat} (x y : WatsonTagged.Word k),
    ∃ e : WatsonRect.Col k, WatsonBoxes.Inside e x ∧ WatsonBoxes.Inside e y

/-- Proof: `WatsonBoxes.walk`. -/
def claim_box_walk : Prop :=
  ∀ (k : Nat) (e : WatsonRect.Col k) (f : WatsonTagged.Word k → Bool),
    WatsonBoxes.Alternates e f →
    ∀ x y : WatsonTagged.Word k, WatsonBoxes.Inside e x → WatsonBoxes.Inside e y →
      (-1 : Int) ^ WatsonTagged.distance x y = WatsonTagged.sign (f x) * WatsonTagged.sign (f y)

/-- Proof: `WatsonBoxes.signs`. -/
def claim_box_signs : Prop :=
  ∀ {k : Nat} {a : WatsonRect.Col k → WatsonTagged.Word k → Bool}, WatsonBoxes.Switch a →
    ∀ {x y : WatsonTagged.Word k} {b d : Bool},
      WatsonBoxes.Permanent a x b → WatsonBoxes.Permanent a y d →
      (-1 : Int) ^ WatsonTagged.distance x y = WatsonTagged.sign b * WatsonTagged.sign d

/-- Proof: `WatsonBoxes.bound`. -/
def claim_box_bound : Prop :=
  ∀ {k n : Nat} {a : WatsonRect.Col k → WatsonTagged.Word k → Bool}, WatsonBoxes.Switch a →
    ∀ w : Fin n → WatsonTagged.Word k, (∀ i j, w i = w j → i = j) →
      (∀ i, ∃ b, ∀ e, WatsonBoxes.Inside e (w i) → a e (w i) = b) → n ≤ 2 ^ k

/-- Proof: `WatsonBoxes.onBox`. -/
def claim_odd_rule : Prop :=
  ∀ {k : Nat} {e : WatsonRect.Col k} {x : WatsonTagged.Word k}, WatsonBoxes.Inside e x →
    WatsonBoxes.oddRule e x = WatsonTagged.oddThrees (WatsonBoxes.paint e x)

/-- Proof: `WatsonBoxes.safe`. -/
def claim_odd_safety : Prop :=
  ∀ {k : Nat} {e : WatsonRect.Col k} {x : WatsonTagged.Word k},
    WatsonBoxes.oddRule e x = true → WatsonBoxes.Inside e x

/-- Proof: `WatsonBoxes.alternating`. -/
def claim_odd_switching : Prop :=
  ∀ k : Nat, WatsonBoxes.Switch (k := k) WatsonBoxes.oddRule

/-- Proof: `WatsonBoxes.permanentExtreme`. -/
def claim_odd_status : Prop :=
  ∀ {k : Nat} {x : WatsonTagged.Word k}, WatsonTagged.Extreme x →
    WatsonBoxes.Permanent WatsonBoxes.oddRule x (WatsonTagged.oddThrees x)

/-- Proof: `WatsonBoxes.sharp`. -/
def claim_odd_sharp : Prop :=
  ∀ k : Nat, WatsonBoxes.Switch (k := k) WatsonBoxes.oddRule ∧
    (∀ (e : WatsonRect.Col k) (x : WatsonTagged.Word k),
      WatsonBoxes.oddRule e x = true → WatsonBoxes.Inside e x) ∧
    ∃ v : Fin (2 ^ k) → WatsonTagged.Word k,
      (∀ i j, v i = v j → i = j) ∧ (∀ x, WatsonTagged.Extreme x ↔ ∃ i, v i = x) ∧
      ∀ x b, WatsonBoxes.Permanent WatsonBoxes.oddRule x b ↔
        (∃ i, v i = x) ∧ b = WatsonTagged.oddThrees x

/-- Proof: `WatsonFifth.fixed_fourth`. -/
def claim_attached_four : Prop :=
  WatsonRect.Partition 4 609

/-- Proof: `WatsonFifth.fixed_fourth_factors`. -/
def claim_attached_four_factors : Prop :=
  WatsonRect.Factors 4 609

/-- Proof: `WatsonFifth.fifth`. -/
def claim_suffix_five : Prop :=
  WatsonRect.Partition 5 2821

/-- Proof: `WatsonFifth.fifth_factors`. -/
def claim_suffix_five_factors : Prop :=
  WatsonRect.Factors 5 2821

/-- Proof: `WatsonResults.counts`. -/
def claim_layer_counts : Prop :=
  (5^4 - 4 * 4^3 = 369) ∧ (369 + (4^4 - 16) = 609) ∧
    (369 + (4^4 - 8) = 617) ∧ (361 + 248 = 609) ∧
    (5^5 - 4^5 - 5 * 4^4 = 821) ∧ (821 - 256 = 565) ∧
    (5^5 + 4^5 - (2^5 + 5 * 4^4) = 2837) ∧
    (1008 + 1008 + 240 + 565 = 2821) ∧ (2821 < 2837)

/-- Proof: `WatsonResults.first_failure`. -/
def claim_conditional_first : Prop :=
  (∀ m, WatsonRect.Partition 1 m → 5 ≤ m) →
    (∀ m, WatsonRect.Partition 2 m → 25 ≤ m) →
    ∃ k, (k = 3 ∨ k = 4) ∧ (∃ m, WatsonRect.Partition k m ∧ m < 5^k) ∧
      ∀ j, 1 ≤ j → j < k → ∀ m, WatsonRect.Partition j m → 5^j ≤ m

/-- Proof: `WatsonFull.Restricted.partition`. -/
def claim_full_partition : Prop :=
  ∀ {k m : Nat}, WatsonFull.Restricted k m → WatsonRect.Partition k m

/-- Proof: `WatsonFull.single_iff`. -/
def claim_full_single : Prop :=
  ∀ {k : Nat} (r : WatsonRect.Row k),
    WatsonFull.Single r ↔ ∃ p : Fin k, r p = 4 ∧ ∀ i : Fin k, r i = 4 → i = p

/-- Proof: `WatsonFull.lower`. -/
def claim_full_lower : Prop :=
  ∀ {k m : Nat}, 2 ≤ k → WatsonFull.Restricted k m →
    5^k + 4^k ≤ m + 2^k + k * 4^(k-1)

/-- Proof: `WatsonFull.attain`. -/
def claim_full_attain : Prop :=
  ∀ {k : Nat}, 2 ≤ k →
    ∃ m : Nat, WatsonFull.Restricted k m ∧ 5^k + 4^k = m + 2^k + k * 4^(k-1)

/-- Proof: `WatsonFull.minimum`. -/
def claim_full_minimum : Prop :=
  ∀ {k : Nat}, 2 ≤ k →
    WatsonFull.Restricted k (WatsonFull.budget k) ∧
    ∀ m : Nat, WatsonFull.Restricted k m → WatsonFull.budget k ≤ m

/-- Proof: `WatsonFull.four`. -/
def claim_full_four : Prop :=
  WatsonFull.Restricted 4 609 ∧ ∀ m : Nat, WatsonFull.Restricted 4 m → 609 ≤ m

/-- Proof: `WatsonFull.five`. -/
def claim_full_five : Prop :=
  WatsonFull.Restricted 5 2837 ∧ ∀ m : Nat, WatsonFull.Restricted 5 m → 2837 ≤ m

/-- Proof: `WatsonAllowed.equivalence`. -/
def claim_allowed_labels : Prop :=
  ∀ k m : Nat, WatsonAllowed.Allowed k m ↔ WatsonFull.Restricted k m

/-- Proof: `WatsonAllowed.minimum_price`. -/
def claim_allowed_price : Prop :=
  ∀ {k : Nat}, 2 ≤ k →
    WatsonAllowed.Allowed k (5^k - k*4^(k-1) + 4^k - 2^k) ∧
    ∀ m : Nat, WatsonAllowed.Allowed k m → 5^k - k*4^(k-1) + 4^k - 2^k ≤ m

/-- Proof: `WatsonAllowed.four`. -/
def claim_allowed_four : Prop :=
  WatsonAllowed.Allowed 4 609 ∧ ∀ m : Nat, WatsonAllowed.Allowed 4 m → 609 ≤ m

/-- Proof: `WatsonAllowed.five`. -/
def claim_allowed_five : Prop :=
  WatsonAllowed.Allowed 5 2837 ∧ ∀ m : Nat, WatsonAllowed.Allowed 5 m → 2837 ≤ m

end RefereeStatement
