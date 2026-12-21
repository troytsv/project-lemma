import Sharp

/-!
# Problem 030 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Reflection.sharp_loss`. -/
def claim_sharp_loss : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  let S := ({0,1,3,12,14,15} : Finset (ZMod p));
  let V := insert 17 S;
  5 ≤ e → u + 2*e ≤ p ∧ (u + 2*e = p ↔ p = 19 ∧ ∃ a v : ZMod p, v ≠ 0 ∧ ((A.image (fun x => a+v*x) =
    S ∧ B.image (fun x => a+v*x) = V) ∨ (A.image (fun x => a+v*x) = V ∧ B.image (fun x => a+v*x) =
    S) ∨ (A.image (fun x => a+v*x) = V ∧ B.image (fun x => a+v*x) = V)))

/-- Proof: `Reflection.sharp_reflections`. -/
def claim_sharp_reflections : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → 5 ≤ B.card → 3*B.card ≤ R.card ∧ (R.card = 3*B.card ↔
    p = 19 ∧ (∃ a u : ZMod p, u ≠ 0 ∧ B.image (fun x => a+u*x) = ({0,1,3,12,14,15} : Finset (ZMod
    p))))

/-- Proof: `Reflection.transfer`. -/
def claim_diagonal_centres : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] (A B : Finset (ZMod p)),
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let C := (A ∩ B).filter fun b => b+b ∉ t;
  2 < p → e = C.card ∧ (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+z=y+y → x=y) ∧ Disjoint (((C ×ˢ C).image fun q
    => q.1 + q.1 - q.2) \ C) (A ∪ B) ∧ s \ t = C.image (fun x => x+x)

/-- Proof: `Reflection.realise`. -/
def claim_reverse_construction : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → 2 < p → B ⊆ Oᶜ ∧ ((Oᶜ ×ˢ B).image fun q => q.1 +
    q.2).card - (((Oᶜ ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2).card = B.card ∧ p -
    (Oᶜ ∪ B).card = O.card

/-- Proof: `Reflection.pair_strict`. -/
def claim_strict_loss : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  4 ≤ e → 3*(e*(e-1)) < (e+3)*(p-u)

/-- Proof: `Reflection.linear`. -/
def claim_linear_loss : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] (A B : Finset (ZMod p)),
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  u+3*e ≤ p+11

/-- Proof: `Reflection.uniform`. -/
def claim_uniform : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], 5 ≤ p → ∀ A B : Finset (ZMod p),
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  u + 2*e ≤ p+2

/-- Proof: `Reflection.exception_iff`. -/
def claim_small_exceptions : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  let C := (A ∩ B).filter fun b => b+b ∉ t;
  5 ≤ p → 3 ≤ e → (p < u + 2*e ↔ (e = 3 ∧ (∃ a u : ZMod p, u ≠ 0 ∧ C.image (fun x => a+u*x) =
    ({0,1,3} : Finset (ZMod p))) ∧ ((p = 7 ∧ u = 3) ∨ (11 ≤ p ∧ u + 5 = p))) ∨ (e = 4 ∧ ((p = 11 ∧
    (∃ a u : ZMod p, u ≠ 0 ∧ C.image (fun x => a+u*x) = ({0,1,3,4} : Finset (ZMod p))) ∧ u = 4) ∨ (p
    = 13 ∧ (∃ a u : ZMod p, u ≠ 0 ∧ C.image (fun x => a+u*x) = ({0,1,3,9} : Finset (ZMod p))) ∧ (u =
    6 ∨ u = 7)))))

/-- Proof: `Reflection.no_missing`. -/
def claim_full_at_equality : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  5 ≤ e → u + 2*e = p → s.card = p

/-- Proof: `Reflection.endpoint`. -/
def claim_endpoint : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  3 ≤ B.card → A.card+2*B.card ≤ p+1 → t.card ≤ A.card+B.card-2 → s.card + 2 ≤ p

/-- Proof: `Reflection.equal`. -/
def claim_equal_boundary : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)}, 3 ≤ B.card → p = 3*B.card-1 → (((B ×ˢ
    B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2).card ≤ 2*B.card-2 → ((B ×ˢ B).image fun
    q => q.1 + q.2).card + 2 ≤ p

/-- Proof: `Reflection.extended`. -/
def claim_extended_endpoint : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  6 ≤ B.card → A.card+2*B.card ≤ p+2 → t.card ≤ A.card+B.card-2 → s.card + 2 ≤ p

/-- Proof: `Reflection.wide`. -/
def claim_larger_region : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  3 ≤ B.card → 2*A.card+3*B.card+9 ≤ 2*p → t.card ≤ A.card+B.card-2 → s.card + 2 ≤ p

/-- Proof: `Reflection.strict_bounds`. -/
def claim_strict_prime : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  let m := B.card * (B.card-1);
  let D := ((B ×ˢ B).image fun q => q.2 - q.1).erase 0;
  let r := fun d => (B.filter fun x => x+d ∈ B).card;
  let E := D.sum (fun d => r d * r (d+d));
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → 4 ≤ B.card → 3*E < B.card*m ∧ 3*m < (B.card+3)*O.card

/-- Proof: `Reflection.group_moments`. -/
def claim_moments : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] {B : Finset G},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  let m := B.card * (B.card-1);
  let D := ((B ×ˢ B).image fun q => q.2 - q.1).erase 0;
  let r := fun d => (B.filter fun x => x+d ∈ B).card;
  let E := D.sum (fun d => r d * r (d+d));
  let f := fun t => (B.filter fun x => x+x-t ∈ B).card;
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → O.sum f = m ∧ O.sum (fun t => f t ^ 2) = m+E ∧ ∀ k :
    ℕ, (2*k+1)*m ≤ m+E+O.card*(k*(k+1))

/-- Proof: `Reflection.group_packing`. -/
def claim_packing : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] {B : Finset G},
  let m := B.card * (B.card-1);
  let D := ((B ×ˢ B).image fun q => q.2 - q.1).erase 0;
  let r := fun d => (B.filter fun x => x+d ∈ B).card;
  let c := fun t => (B.filter fun x => t-x ∈ B).card;
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → (∀ b ∈ B, ∀ v ∈ B, v ≠ b → 2*r (v-b)+c (b+v) ≤
    B.card+2) ∧ (∀ b ∈ B, (B.erase b).sum (fun v => c (b+v)) + 1 = (B.erase b).sum (fun v => r
    (v-b))+B.card) ∧ (∃ q : ℕ, D.sum (fun d => r d ^ 2) = m + 8*q)

/-- Proof: `Reflection.group_bound`. -/
def claim_group_correlation : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] {B : Finset G},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  let m := B.card * (B.card-1);
  let D := ((B ×ˢ B).image fun q => q.2 - q.1).erase 0;
  let r := fun d => (B.filter fun x => x+d ∈ B).card;
  let E := D.sum (fun d => r d * r (d+d));
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → Function.Injective (fun x : G => x+x) →
    Function.Injective (fun x : G => x+x+x) → (∀ d : G, d ≠ 0 → 2*(r d + r (d+d)) ≤ B.card + r
    (d+d+d)) ∧ 3*E ≤ B.card*m ∧ 3*m ≤ (B.card+3)*O.card ∧ (3*E = B.card*m → ∀ d ∈ D, 3*r d = B.card
    ∧ r (d+d) = r d ∧ r (d+d+d) = r d)

/-- Proof: `Reflection.four_classification`. -/
def claim_four : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → B.card = 4 → (R.card < 12 ↔ (p = 11 ∧ (∃ a u : ZMod
    p, u ≠ 0 ∧ B.image (fun x => a+u*x) = ({0,1,3,4} : Finset (ZMod p)))) ∨ (p = 13 ∧ (∃ a u : ZMod
    p, u ≠ 0 ∧ B.image (fun x => a+u*x) = ({0,1,3,9} : Finset (ZMod p)))))

/-- Proof: `Reflection.five_minimum`. -/
def claim_five : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)}, (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) →
    B.card = 5 → 16 ≤ ((B ×ˢ B).image fun q => q.1 + q.1 - q.2).card

/-- Proof: `Reflection.witness11`. -/
def claim_exact_endpoint : Prop :=
  let A : Finset (ZMod 11) := {0,1,2,5};
  let B : Finset (ZMod 11) := {0,1,2,5};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 4 ∧ B.card = 4 ∧ t.card = 6 ∧ s.card = 9

/-- Proof: `Reflection.witness7`. -/
def claim_two_insufficient : Prop :=
  let A : Finset (ZMod 7) := {0,1,3,4};
  let B : Finset (ZMod 7) := {0,1};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 4 ∧ B.card = 2 ∧ t.card = 4 ∧ s.card = 6

/-- Proof: `Reflection.witness13`. -/
def claim_exception_thirteen : Prop :=
  let A : Finset (ZMod 13) := {0,1,3,7,8,9,11};
  let B : Finset (ZMod 13) := {0,1,3,9};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 7 ∧ B.card = 4 ∧ t.card = 9 ∧ s.card = 13

/-- Proof: `Reflection.witness5`. -/
def claim_five_insufficient : Prop :=
  let A : Finset (ZMod 13) := {0,1,3,8,9};
  let B : Finset (ZMod 13) := {0,1,3,8,9};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 5 ∧ B.card = 5 ∧ t.card = 8 ∧ s.card = 12

/-- Proof: `Reflection.witness19`. -/
def claim_extremal_pair : Prop :=
  let A : Finset (ZMod 19) := {0,1,3,12,14,15,17};
  let B : Finset (ZMod 19) := {0,1,3,12,14,15};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 7 ∧ B.card = 6 ∧ t.card = 13 ∧ s.card = 19

/-- Proof: `Reflection.very_small`. -/
def claim_tiny_prime : Prop :=
  let A : Finset (ZMod 3) := {0,1};
  let B : Finset (ZMod 3) := {0,1};
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  A.card = 2 ∧ B.card = 2 ∧ t.card = 1 ∧ s.card = 3

/-- Proof: `Reflection.witness17`. -/
def claim_five_attained : Prop :=
  let B : Finset (ZMod 17) := {0,1,3,7,8};
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) ∧ ((B ×ˢ B).image fun q => q.1 + q.1 - q.2).card = 16

/-- Proof: `Reflection.need_free`. -/
def claim_progression_control : Prop :=
  let B : Finset (ZMod 19) := {0,1,2,3,4};
  ¬(∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) ∧ ((B ×ˢ B).image fun q => q.1 + q.1 - q.2).card = 13

/-- Proof: `Reflection.seed_facts`. -/
def claim_extremal_set : Prop :=
  let B : Finset (ZMod 19) := {0,1,3,12,14,15};
  let W := insert 17 B;
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  B.card = 6 ∧ (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) ∧ R.card = 18 ∧ Oᶜ = W ∧ W.card = 7 ∧ ((B
    ×ˢ W).image fun q => q.1 + q.2).card - (((B ×ˢ W).filter fun q => q.1 ≠ q.2).image fun q => q.1
    + q.2).card = 6 ∧ ((W ×ˢ B).image fun q => q.1 + q.2).card - (((W ×ˢ B).filter fun q => q.1 ≠
    q.2).image fun q => q.1 + q.2).card = 6 ∧ ((W ×ˢ W).image fun q => q.1 + q.2).card - (((W ×ˢ
    W).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2).card = 6

/-- Proof: `Reflection.three_cases`. -/
def claim_three : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  let O := R \ B;
  5 ≤ p → (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → B.card = 3 → O.card < 2*B.card → (∃ a u :
    ZMod p, u ≠ 0 ∧ B.image (fun x => a+u*x) = ({0,1,3} : Finset (ZMod p))) ∧ ((p = 7 ∧ O.card = 4)
    ∨ (11 ≤ p ∧ O.card = 5))

end RefereeStatement
