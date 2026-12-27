import AbelianClaims
import AbelianWitness
import GridCases
import FourFibresLiteral
import FourClaims
import FourTrap
import StableClaims
import StableLiteral
import PlaneCases
import StableFibreKeep
import StableFive
import StableFibreFault
import StableFibreLiteral
import StableFiveLiteral
import StableFiveEndpoint
import JointClaims
import RecClaims

/-!
# Problem 038 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `AbelianTriple.Checked.sum_bound`. -/
def claim_triple_sum_bound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
    T.card = 3 →
    2 * S.card ≤ ((S ×ˢ T).image fun p => p.1 + p.2).card

/-- Proof: `AbelianTriple.integer_sum`. -/
def claim_triple_integer_specialization : Prop :=
  ∀ S T : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i+k=2*j → i=j) → (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i+k=2*j
    → i=j) → T.card = 3 → 2*S.card ≤ ((S ×ˢ T).image fun xy => xy.1+xy.2).card

/-- Proof: `AbelianTriple.Checked.connected_excess`. -/
def claim_triple_connected_excess : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
    T.card = 3 →
    (S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → A ≠ S → ¬ Disjoint ((A ×ˢ T).image fun p => p.1 + p.2) (((S
    \ A) ×ˢ T).image fun p => p.1 + p.2)) →
    (((S ×ˢ T).image fun p => p.1 + p.2).card = 2 * S.card ∨ ((S ×ˢ T).image fun p => p.1 +
    p.2).card = 2 * S.card + 1) ∧
    (((S ×ˢ T).image fun p => p.1 + p.2).card = 2 * S.card + 1 ↔ ∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, ((((
    {x} : Finset G) ×ˢ T).image fun p => p.1 + p.2) ∩ (((B.erase x) ×ˢ T).image fun p => p.1 +
    p.2)).card ≤ 1)

/-- Proof: `AbelianTriple.Checked.tree_count`. -/
def claim_triple_tree_count : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
    T.card = 3 →
    ∃ F : Finset (Finset G),
    (∀ C : Finset G, C ∈ F ↔ C ⊆ S ∧ (C.Nonempty ∧ ∀ A ⊆ C, A.Nonempty → A ≠ C → ¬ Disjoint ((A ×ˢ
    T).image fun p => p.1 + p.2) (((C \ A) ×ˢ T).image fun p => p.1 + p.2)) ∧
      Disjoint ((C ×ˢ T).image fun p => p.1 + p.2) (((S \ C) ×ˢ T).image fun p => p.1 + p.2) ∧
      (∀ B ⊆ C, B.Nonempty → ∃ x ∈ B, (((( {x} : Finset G) ×ˢ T).image fun p => p.1 + p.2) ∩
    (((B.erase x) ×ˢ T).image fun p => p.1 + p.2)).card ≤ 1)) ∧
    ((S ×ˢ T).image fun p => p.1 + p.2).card = 2 * S.card + F.card

/-- Proof: `AbelianTriple.Checked.two_representatives`. -/
def claim_triple_two_representatives : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
    T.card = 3 →
    ∃ f : {x // x ∈ S} × Fin 2 → G, Function.Injective f ∧
      ∀ z, ∃ t ∈ T, f z = z.1.val + t

/-- Proof: `AbelianTriple.cyclic_equality`. -/
def claim_triple_cyclic_equality : Prop :=
  let S : Finset (ZMod 8) := {0,1,3};
  S.card = 3 ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) ∧ ((S ×ˢ S).image fun p =>
    p.1 + p.2) = {0,1,2,3,4,6} ∧ ((S ×ˢ S).image fun p => p.1 + p.2).card = 6

/-- Proof: `AbelianTriple.weak_fails`. -/
def claim_triple_weak_fails : Prop :=
  let S : Finset (ZMod 2 × ZMod 2) := {(0,0),(1,0),(0,1)};
  S.card = 3 ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = z) ∧ ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x
    + z = y + y → x = y ∧ y = z) ∧ ((S ×ˢ S).image fun p => p.1 + p.2).card = 4

/-- Proof: `AbelianTriple.ternary_equality`. -/
def claim_triple_ternary_equality : Prop :=
  let S : Finset (ZMod 3 × ZMod 3) := {(1,0),(2,0),(0,1),(0,2)};
  let T : Finset (ZMod 3 × ZMod 3) := {(0,0),(1,0),(0,1)};
  S.card = 4 ∧ T.card = 3 ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) ∧ (∀ x ∈ T, ∀
    y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) ∧
  ((S ×ˢ T).image fun p => p.1 + p.2).card = 8 ∧
  let a : ZMod 3 × ZMod 3 := (1,0); let b : ZMod 3 × ZMod 3 := (2,0);
  let c : ZMod 3 × ZMod 3 := (0,1); let d : ZMod 3 × ZMod 3 := (0,2);
  a + a = b ∧ c + c = d ∧ a + c = c + a ∧ b + a = d + c

/-- Proof: `AbelianTriple.columns_collapse`. -/
def claim_triple_no_integer_model : Prop :=
  ∀ a b c d p q : ℤ, a+p=b → c+q=d → a+q=c+p → b+p=d+q → p=q

/-- Proof: `AbelianFour.GridChecks.checked`. -/
def claim_grid_grid : Prop :=
  ∀ (G : Type) [AddCommGroup G] (S : Finset G) (a b : G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) →
    (∃ x, x ∈ S) → a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    a+a ≠ 0 → b+b ≠ 0 →
    (∀ x : G, ((x ∈ S ↔ x+a ∈ S) ↔ (x+b ∈ S ↔ x+a+b ∈ S))) →
    AbelianFour.Plane a b ∧
    (∀ x ∈ S, ∃ z : G, (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
      ∀ y : G,
      (y-z = 0 ∨ (y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b) ∨
         y-z = a+b ∨ y-z = a-b ∨ y-z = -a+b ∨ y-z = -a-b) →
      (y ∈ S ↔ (y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)))

/-- Proof: `AbelianFour.GridChecks.four`. -/
def claim_grid_two_torsion : Prop :=
  let S : Finset (ZMod 4) := {0,1}
  let a : ZMod 4 := 1
  let b : ZMod 4 := 2
  let T : Finset (ZMod 4) := {0,1,2,3}
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧ (∃ x, x ∈ S) ∧ T.card = 4 ∧
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ b ≠ -a ∧ a+a ≠ 0 ∧ b+b = 0 ∧
  (∀ x, ((x ∈ S ↔ x+a ∈ S) ↔ (x+b ∈ S ↔ x+a+b ∈ S))) ∧
  (∀ x, ((x ∈ S ↔ x+b ∈ S) ↔ (x+a ∈ S ↔ x+b+a ∈ S))) ∧
  a+a+a ≠ 0 ∧ b+b+b ≠ 0 ∧
  ((S ×ˢ T).image fun p => p.1+p.2).card = 2*S.card ∧
  ¬ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z)

/-- Proof: `AbelianFour.GridChecks.line`. -/
def claim_grid_occupied_line : Prop :=
  let S : Finset (ZMod 3 × ZMod 4) := {(0,0),(1,0),(2,0)}
  let a : ZMod 3 × ZMod 4 := (1,0)
  let b : ZMod 3 × ZMod 4 := (0,1)
  let T : Finset (ZMod 3 × ZMod 4) := {(0,0),(1,0),(0,1),(1,1)}
  ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧ (∃ x, x ∈ S) ∧ T.card = 4 ∧
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a ≠ 0 ∧ b+b ≠ 0 ∧
  (∀ x, ((x ∈ S ↔ x+a ∈ S) ↔ (x+b ∈ S ↔ x+a+b ∈ S))) ∧
  b+b+b ≠ 0 ∧ ((S ×ˢ T).image fun p => p.1+p.2).card = 2*S.card

/-- Proof: `AbelianFour.GridChecks.eighteen`. -/
def claim_grid_product : Prop :=
  let S : Finset (ZMod 3 × ZMod 3 × ZMod 2) := {(2,1,1),(0,1,1),(1,2,1),(1,0,1)}
  let a : ZMod 3 × ZMod 3 × ZMod 2 := (1,0,0)
  let b : ZMod 3 × ZMod 3 × ZMod 2 := (0,1,0)
  let T : Finset (ZMod 3 × ZMod 3 × ZMod 2) := {(1,1,1),(2,1,1),(1,2,1),(2,2,1)}
  S.card = 4 ∧ T.card = 4 ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧ (∃ x, x ∈ S) ∧
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a ≠ 0 ∧ b+b ≠ 0 ∧
  (∀ x, ((x ∈ S ↔ x+a ∈ S) ↔ (x+b ∈ S ↔ x+a+b ∈ S))) ∧
  ((S ×ˢ T).image fun p => p.1+p.2).card = 8 ∧ (1,1,0) ∉ ((S ×ˢ T).image fun p => p.1+p.2)

/-- Proof: `AbelianFour.GridChecks.live`. -/
def claim_grid_live : Prop :=
  let S : Finset (ZMod 3 × ZMod 3 × ZMod 2) := {(2,1,1),(0,1,1),(1,2,1),(1,0,1)}
  let a : ZMod 3 × ZMod 3 × ZMod 2 := (1,0,0)
  let b : ZMod 3 × ZMod 3 × ZMod 2 := (0,1,0)
  AbelianFour.Plane a b ∧
    (∀ x ∈ S, ∃ z : ZMod 3 × ZMod 3 × ZMod 2, (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
      ∀ y : ZMod 3 × ZMod 3 × ZMod 2,
      (y-z = 0 ∨ (y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b) ∨
         y-z = a+b ∨ y-z = a-b ∨ y-z = -a+b ∨ y-z = -a-b) →
      (y ∈ S ↔ (y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)))

/-- Proof: `AbelianFour.Checked.equality`. -/
def claim_equality_equality : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    S.Nonempty →
    (((∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
     (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧ T.card = 4 ∧ ((S ×ˢ T).image fun p =>
    p.1+p.2).card = 2*S.card) ↔
    ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ AbelianFour.Plane a b ∧
    (let inside := fun v : G =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    (∀ x ∈ S, ∃ z : G,
      (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
      ∀ y : G, inside (y-z) → (y ∈ S ↔ y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, inside (x+z-(y+y)) → inside (x-y) ∧ inside (y-z))))

/-- Proof: `AbelianFour.Checked.physical_equality`. -/
def claim_equality_full_classification : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
      S.Nonempty → T.card = 4 →
      (((∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z =
    y+y → x = y ∧ y = z) ∧ ((S ×ˢ T).image fun p => p.1+p.2).card = 2 * S.card) ↔
        ∃ t a b : G,
          T = {t, t+a, t+b, t+a+b} ∧
          (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) ∧
          (let inside := fun v : G =>
             v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
             v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
           (∀ x ∈ S, ∃ z : G,
             (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
             ∀ y : G, inside (y-z) →
               (y ∈ S ↔ y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)) ∧
           (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, inside (x+z-(y+y)) →
             inside (x-y) ∧ inside (y-z))))

/-- Proof: `AbelianFour.Checked.parametrization`. -/
def claim_equality_all_centers : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (S.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
     (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧ T.card = 4 ∧ ((S ×ˢ T).image fun p =>
    p.1+p.2).card = 2*S.card) ↔
    ∃ (t a b : G) (Z : Finset G), T = {t,t+a,t+b,t+a+b} ∧ AbelianFour.Plane a b ∧ Z.Nonempty ∧
    (let inside := fun v : G =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    (∀ x ∈ Z, ∀ y ∈ Z, inside (x-y) → x = y) ∧ (let H := AddSubgroup.closure ({a,b} : Set G)
    let Q : Finset (G ⧸ H) := by classical exact Z.image (QuotientAddGroup.mk' H)
    (∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x+z = y+y → x = y ∧ y = z)) ∧ S = Z.biUnion fun z =>
    {z+a,z-a,z+b,z-b})

/-- Proof: `AbelianFour.Checked.construction`. -/
def claim_equality_construct : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (Z : Finset G) (t a b : G),
      Z.Nonempty →
      (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) →
      let inside := fun v : G =>
        v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
        v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
      (∀ x ∈ Z, ∀ y ∈ Z, inside (x-y) → x = y) →
      (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, inside (x+z-(y+y)) →
        inside (x-y) ∧ inside (y-z)) →
      let S : Finset G := Z.biUnion fun z => {z+a, z-a, z+b, z-b}
      let T : Finset G := {t, t+a, t+b, t+a+b}
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y
    → x = y ∧ y = z) ∧ T.card = 4 ∧ S.card = 4 * Z.card ∧
        ((S ×ˢ T).image fun p => p.1+p.2).card = 2 * S.card

/-- Proof: `AbelianFour.Checked.choose_centers`. -/
def claim_equality_change_centers : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (Z : Finset G) (t a b : G),
    AbelianFour.Plane a b →
    let inside := fun v : G =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    (∀ x ∈ Z, ∀ y ∈ Z, inside (x-y) → x = y) → ∀ c : G → G, (∀ x ∈ Z, inside (c x-x)) →
    let R : Finset G := (Z.image c).biUnion fun z => {z+a,z-a,z+b,z-b}
    let T : Finset G := {t,t+a,t+b,t+a+b}
    ((∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x+z = y+y → x = y ∧ y = z) ↔ (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, inside
    (x+z-(y+y)) → inside (x-y) ∧ inside (y-z))) ∧ R.card = 4*Z.card ∧ ((R ×ˢ T).image fun p =>
    p.1+p.2).card = 8*Z.card

/-- Proof: `AbelianFour.Checked.occupied_iff`. -/
def claim_equality_same_cosets : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (Z : Finset G) (a b : G), AbelianFour.Plane a b →
    let inside := fun v : G =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    ∀ c : G → G, (∀ x ∈ Z, inside (c x-x)) → ∀ u : G,
    let R : Finset G := (Z.image c).biUnion fun z => {z+a,z-a,z+b,z-b}
    (∃ y ∈ R, inside (u-y)) ↔ ∃ x ∈ Z, inside (u-x)

/-- Proof: `AbelianFour.Checked.order_nine`. -/
def claim_equality_nine_points : Prop :=
  ∀ (G : Type) [AddCommGroup G] (a b : G), AbelianFour.Plane a b →
    ∃ K : Finset G, K.card = 9 ∧ ∀ x, x ∈ K ↔ x ∈ AddSubgroup.closure ({a,b} : Set G)

/-- Proof: `AbelianFour.Checked.actual_quotient`. -/
def claim_equality_actual_quotient : Prop :=
  ∀ (G : Type) [AddCommGroup G] (a b : G) (S : Finset G), AbelianFour.Plane a b →
    let inside := fun v : G =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    (∀ x ∈ S, ∃ z : G,
      (x-z = a ∨ x-z = -a ∨ x-z = b ∨ x-z = -b) ∧
      ∀ y : G, inside (y-z) → (y ∈ S ↔ y-z = a ∨ y-z = -a ∨ y-z = b ∨ y-z = -b)) → ((∀ x ∈ S, ∀ y ∈
    S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ↔
    (let H := AddSubgroup.closure ({a,b} : Set G)
    let Q : Finset (G ⧸ H) := by classical exact S.image (QuotientAddGroup.mk' H)
    (∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x+z = y+y → x = y ∧ y = z)))

/-- Proof: `AbelianFour.Checked.pair_count`. -/
def claim_equality_two_representations : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) → T.card = 4 → ((S ×ˢ T).image fun p =>
    p.1+p.2).card = 2*S.card →
    ∀ z ∈ ((S ×ˢ T).image fun p => p.1+p.2), ((S ×ˢ T).filter fun p => p.1+p.2 = z).card = 2

/-- Proof: `AbelianFour.Checked.above_four`. -/
def claim_equality_five_shifts : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) → S.Nonempty → 5 ≤ T.card → 2*S.card <
    ((S ×ˢ T).image fun p => p.1+p.2).card

/-- Proof: `AbelianFour.Literal.eight_sums`. -/
def claim_equality_eight_sums : Prop :=
  let S : Finset (ZMod 3 × ZMod 3) := {(0,0),(0,1),(1,0),(1,1)}
  let T : Finset (ZMod 3 × ZMod 3) := {(0,0),(0,1),(1,2),(2,2)}
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
     (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧ S.card = 4 ∧ T.card = 4 ∧
  ((S ×ˢ T).image fun p => p.1+p.2) = {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)} ∧
  ((S ×ˢ T).image fun p => p.1+p.2).card = 8 ∧ ((S ×ˢ T).image fun p => p.1+p.2).card = 2*S.card

/-- Proof: `AbelianFour.Literal.nine_sums`. -/
def claim_equality_nine_sums : Prop :=
  let S : Finset (ZMod 3 × ZMod 3) := {(0,0),(0,1),(1,0),(1,1)}
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧ S.card = 4 ∧
  ((S ×ˢ S).image fun p => p.1+p.2) = {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)} ∧
  ((S ×ˢ S).image fun p => p.1+p.2).card = 9 ∧ ((S ×ˢ S).image fun p => p.1+p.2).card ≠ 2*S.card

/-- Proof: `AbelianFour.Literal.center_trap`. -/
def claim_equality_bad_quotient : Prop :=
  let a : (ZMod 6 × ZMod 3) := (2,0)
  let b : (ZMod 6 × ZMod 3) := (0,1)
  let Z : Finset (ZMod 6 × ZMod 3) := {0,(1,0)}
  let S : Finset (ZMod 6 × ZMod 3) := Z.biUnion fun z => {z+a,z-a,z+b,z-b}
  let T : Finset (ZMod 6 × ZMod 3) := {0,0+a,0+b,0+a+b}
  let inside := fun v : (ZMod 6 × ZMod 3) =>
      v = 0 ∨ (v = a ∨ v = -a ∨ v = b ∨ v = -b) ∨
      v = a+b ∨ v = a-b ∨ v = -a+b ∨ v = -a-b;
    (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, x+z = y+y → x = y ∧ y = z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y →
    x = y ∧ y = z) ∧ Z.card = 2 ∧
    (∀ x ∈ Z, ∀ y ∈ Z, inside (x-y) → x = y) ∧ ¬ (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, inside (x+z-(y+y)) →
    inside (x-y) ∧ inside (y-z)) ∧ S.card = 8 ∧ T.card = 4 ∧ ((S ×ˢ T).image fun p => p.1+p.2).card
    = 16 ∧
    (2,0) ∈ S ∧ (5,0) ∈ S ∧ ((2,0) : (ZMod 6 × ZMod 3)) + (2,0) = ((5,0) : (ZMod 6 × ZMod 3)) +
    (5,0) ∧
    ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z)

/-- Proof: `AbelianFour.Stability.Checked.uniform_floor`. -/
def claim_charges_uniform_floor : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    2*S.card ≤ ((S ×ˢ T).image fun r => r.1+r.2).card

/-- Proof: `AbelianFour.Stability.Checked.multiplicities`. -/
def claim_charges_multiplicities : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card = 1).card ≤
    4*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card) ∧
    (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card = 3).card ≤
    2*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Checked.odd_counts`. -/
def claim_charges_odd_counts : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card = 1).card +
    (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card = 3).card ≤
    6*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Checked.all_charges`. -/
def claim_charges_all_charges : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → i-j=k-l → i=k ∧ j=l) →
    S.card ≤ 5*(((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card =
    1).card +
      2*(((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card =
    3).card

/-- Proof: `AbelianFour.Stability.Checked.by_differences`. -/
def claim_charges_by_differences : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → i-j=k-l → i=k ∧ j=l) →
    S.card ≤ 24*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Checked.by_shape`. -/
def claim_charges_by_shape : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (¬ ∃ t a b : G, T = {t, t+a, t+b, t+a+b}) →
    S.card ≤ 24*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Checked.ratio`. -/
def claim_charges_ratio : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (¬ ∃ t a b : G, T = {t, t+a, t+b, t+a+b}) →
    49*S.card ≤ 24*((S ×ˢ T).image fun r => r.1+r.2).card

/-- Proof: `AbelianFour.Stability.Checked.forces_rectangle`. -/
def claim_charges_forces_rectangle : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    24*(((S ×ˢ T).image fun r => r.1+r.2).card - 2*S.card) < S.card →
    ∃ t a b : G, T = {t, t+a, t+b, t+a+b}

/-- Proof: `AbelianFour.Stability.Literal.cyclic`. -/
def claim_charges_cyclic : Prop :=
  let S : Finset (ZMod 14) := {0,13,10}
  let T : Finset (ZMod 14) := {0,1,4,6}
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧
    y=z) ∧
  (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → i-j=k-l → i=k ∧ j=l) ∧ S.card = 3 ∧ T.card = 4 ∧
  ((S ×ˢ T).image fun r => r.1+r.2).card = 10 ∧ (((S ×ˢ T).image fun r => r.1+r.2).filter fun z =>
    (T.filter fun i => z-i ∈ S).card = 1).card = 9 ∧
  (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈ S).card = 3).card = 1
    ∧ (0 : ZMod 14) ∈ (((S ×ˢ T).image fun r => r.1+r.2).filter fun z => (T.filter fun i => z-i ∈
    S).card = 3)

/-- Proof: `AbelianFour.Stability.Literal.repeated`. -/
def claim_charges_repeated : Prop :=
  let S : Finset (ZMod 6 × ZMod 3) := {(2,0),(5,0),(4,0),(1,0),(0,1),(3,1),(0,2),(3,2)}
  let T : Finset (ZMod 6 × ZMod 3) := {(0,0),(2,0),(0,1),(5,1)}
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x=y ∨ x=z ∨ y=z) ∧
  ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧
    y=z) ∧ (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → i-j=k-l → i=k ∧ j=l) ∧
  S.card = 8 ∧ T.card = 4 ∧ ((S ×ˢ T).image fun r => r.1+r.2).card = 16 ∧ 24*((S ×ˢ T).image fun r
    => r.1+r.2).card < 49*S.card

/-- Proof: `AbelianFour.Stability.Checks.checked`. -/
def claim_plane_raw : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
      T.card = 4 →
      (∃ t a b : G, T = {t, t+a, t+b, t+a+b}) →
      (¬ ∃ t a b : G, T = {t, t+a, t+b, t+a+b} ∧
        a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) →
      (((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
        ((S ×ˢ T).filter fun p => p.1 + p.2 = z).card = 1).card +
      (((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
        ((S ×ˢ T).filter fun p => p.1 + p.2 = z).card = 3).card ≤
        6 * (((S ×ˢ T).image fun p => p.1 + p.2).card - 2 * S.card) →
      S.card ≤ 24 * (((S ×ˢ T).image fun p => p.1 + p.2).card - 2 * S.card)

/-- Proof: `AbelianFour.Stability.Checks.four`. -/
def claim_plane_four : Prop :=
  let S : Finset (ZMod 4 × ZMod 3) := {(0,0),(1,0),(2,1),(3,1)}
  let T : Finset (ZMod 4 × ZMod 3) := {(1,2),(2,2),(1,0),(2,0)}
  let a : ZMod 4 × ZMod 3 := (1,0)
  let b : ZMod 4 × ZMod 3 := (0,1)
  let U := (S ×ˢ T).image fun p => p.1+p.2
  let X := (S ∪ S.image (fun x => x-b)).filter fun y => ¬ (y ∈ S ↔ y+b ∈ S)
  let Y := (X ∪ X.image (fun x => x-a)).filter fun y => ¬ (y ∈ X ↔ y+a ∈ X)
  (¬ ∃ t u v, T = {t,t+u,t+v,t+u+v} ∧ AbelianFour.Plane u v) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧
  S.card = 4 ∧ T.card = 4 ∧ U.card = 10 ∧
  (U.filter fun z => (T.filter fun j => z-j ∈ S).card = 1).card = 4 ∧
  (U.filter fun z => (T.filter fun j => z-j ∈ S).card = 3).card = 0 ∧
  (∀ j : ZMod 4, (j,0) ∈ X) ∧
  X.card = 8 ∧ Y.card = 4

/-- Proof: `AbelianFour.Stability.Checks.five`. -/
def claim_plane_five : Prop :=
  let S : Finset (ZMod 3 × ZMod 5) := {(0,0),(1,0),(0,1)}
  let T : Finset (ZMod 3 × ZMod 5) := {(2,4),(0,4),(2,0),(0,0)}
  let a : ZMod 3 × ZMod 5 := (1,0)
  let b : ZMod 3 × ZMod 5 := (0,1)
  let U := (S ×ˢ T).image fun p => p.1+p.2
  let X := (S ∪ S.image (fun x => x-a)).filter fun y => ¬ (y ∈ S ↔ y+a ∈ S)
  let Y := (X ∪ X.image (fun x => x-b)).filter fun y => ¬ (y ∈ X ↔ y+b ∈ X)
  (¬ ∃ t u v, T = {t,t+u,t+v,t+u+v} ∧ AbelianFour.Plane u v) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧
  S.card = 3 ∧ T.card = 4 ∧ U.card = 8 ∧
  (U.filter fun z => (T.filter fun j => z-j ∈ S).card = 1).card = 5 ∧
  (U.filter fun z => (T.filter fun j => z-j ∈ S).card = 3).card = 1 ∧
  X.card = 4 ∧ Y.card = 6

/-- Proof: `AbelianFour.Stability.Checks.lifted`. -/
def claim_plane_lifted : Prop :=
  let S : Finset (ZMod 6 × ZMod 3) := {(1,0),(4,0),(2,0),(5,0),(0,1),(3,1),(0,2),(3,2)}
  let T : Finset (ZMod 6 × ZMod 3) := {(0,0),(1,0),(0,1),(1,1)}
  let a : ZMod 6 × ZMod 3 := (1,0)
  let b : ZMod 6 × ZMod 3 := (0,1)
  let U := (S ×ˢ T).image fun p => p.1+p.2
  let X := (S ∪ S.image (fun x => x-b)).filter fun y => ¬ (y ∈ S ↔ y+b ∈ S)
  let Y := (X ∪ X.image (fun x => x-a)).filter fun y => ¬ (y ∈ X ↔ y+a ∈ X)
  (¬ ∃ t u v, T = {t,t+u,t+v,t+u+v} ∧ AbelianFour.Plane u v) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = z) ∧
  ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = y ∧ y = z) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z = y+y → x = y ∧ y = z) ∧
  S.card = 8 ∧ T.card = 4 ∧ U.card = 16 ∧
  (∀ z ∈ U, (T.filter fun j => z-j ∈ S).card = 2) ∧
  Y.card = 0

/-- Proof: `AbelianFour.Stability.Joint.Checked.floor_bound`. -/
def claim_joint_floor_bound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    2*S.card ≤ ((S ×ˢ T).image fun pair => pair.1+pair.2).card

/-- Proof: `AbelianFour.Stability.Joint.Checked.five_shifts`. -/
def claim_joint_five_shifts : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    5 ≤ T.card →
    S.card ≤ 7*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Joint.Checked.gap`. -/
def claim_joint_gap : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    (¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)) →
    S.card ≤ 24*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card)

/-- Proof: `AbelianFour.Stability.Joint.Checked.expansion`. -/
def claim_joint_expansion : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    (¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)) →
    49*S.card ≤ 24*((S ×ˢ T).image fun pair => pair.1+pair.2).card

/-- Proof: `AbelianFour.Stability.Joint.Checked.must_plane`. -/
def claim_joint_must_plane : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    24*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card) < S.card →
    T.card = 4 ∧ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧
    b+b+b=0)

/-- Proof: `AbelianFour.Stability.Joint.Checked.only_empty`. -/
def claim_joint_only_empty : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    (¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)) →
    ∀ U : Finset G, U ⊆ S → (((U ×ˢ T).image fun pair => pair.1+pair.2).card = 2*U.card ↔ U = ∅)

/-- Proof: `AbelianFour.Stability.Joint.Checked.on_plane`. -/
def claim_joint_on_plane : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    ∀ t a b : G, T = {t,t+a,t+b,t+a+b} → (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0) →
    ∃ R : Finset G, R ⊆ S ∧
        (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧ ({z+a,z-a,z+b,z-b} : Finset
    G) ⊆ S) ∧
        S.card - R.card ≤ 4*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card) ∧
        ((R ×ˢ T).image fun pair => pair.1+pair.2).card = 2*R.card ∧
        (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun pair => pair.1+pair.2).card = 2*U.card → U ⊆ R)
    ∧
        (∀ x ∈ R, ∃ z : G, (x-z=a ∨ x-z= -a ∨ x-z=b ∨ x-z= -b) ∧
        ∀ y : G, (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z=
    -a-b) → (y ∈ R ↔ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b))) ∧
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
          (x+z-(y+y)=0 ∨ (x+z-(y+y)=a ∨ x+z-(y+y)= -a ∨ x+z-(y+y)=b ∨ x+z-(y+y)= -b) ∨ x+z-(y+y)=a+b
    ∨ x+z-(y+y)=a-b ∨ x+z-(y+y)= -a+b ∨ x+z-(y+y)= -a-b) →
          (x-y=0 ∨ (x-y=a ∨ x-y= -a ∨ x-y=b ∨ x-y= -b) ∨ x-y=a+b ∨ x-y=a-b ∨ x-y= -a+b ∨ x-y= -a-b)
    ∧ (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b))

/-- Proof: `AbelianFour.Stability.Joint.Checked.greatest`. -/
def claim_joint_greatest : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    ∃! R : Finset G, R ⊆ S ∧ ((R ×ˢ T).image fun pair => pair.1+pair.2).card = 2*R.card ∧
      ∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun pair => pair.1+pair.2).card = 2*U.card → U ⊆ R

/-- Proof: `AbelianFour.Stability.Joint.Checked.stability`. -/
def claim_joint_stability : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    24*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card) < S.card →
    T.card = 4 ∧ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧
    b+b+b=0) ∧
      ∃ R : Finset G, R ⊆ S ∧ R.Nonempty ∧
        S.card - R.card ≤ 4*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card) ∧
        ((R ×ˢ T).image fun pair => pair.1+pair.2).card = 2*R.card ∧
        (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun pair => pair.1+pair.2).card = 2*U.card → U ⊆ R)
    ∧
        (∀ x ∈ R, ∃ z : G, (x-z=a ∨ x-z= -a ∨ x-z=b ∨ x-z= -b) ∧
        ∀ y : G, (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z=
    -a-b) → (y ∈ R ↔ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b))) ∧
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
          (x+z-(y+y)=0 ∨ (x+z-(y+y)=a ∨ x+z-(y+y)= -a ∨ x+z-(y+y)=b ∨ x+z-(y+y)= -b) ∨ x+z-(y+y)=a+b
    ∨ x+z-(y+y)=a-b ∨ x+z-(y+y)= -a+b ∨ x+z-(y+y)= -a-b) →
          (x-y=0 ∨ (x-y=a ∨ x-y= -a ∨ x-y=b ∨ x-y= -b) ∨ x-y=a+b ∨ x-y=a-b ∨ x-y= -a+b ∨ x-y= -a-b)
    ∧ (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b))

/-- Proof: `AbelianFour.Stability.Joint.exact_cost`. -/
def claim_joint_exact_cost : Prop :=
  ∀ r : ℕ, let T : Finset ((ZMod 3 × ZMod 3) × ℤ) := {((0,0),0),((0,1),0),((1,0),0),((1,1),0)};
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) ∧ T.card = 4 ∧
    ∃ S R : Finset ((ZMod 3 × ZMod 3) × ℤ), (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧
    S.card = 4*(r+1) ∧
      ((S ×ˢ T).image fun pair => pair.1+pair.2).card = 2*S.card+1 ∧ R ⊆ S ∧ R.card = 4*r ∧
      ((R ×ˢ T).image fun pair => pair.1+pair.2).card = 2*R.card ∧
      ∀ U : Finset ((ZMod 3 × ZMod 3) × ℤ), U ⊆ S → ((U ×ˢ T).image fun pair => pair.1+pair.2).card
    = 2*U.card → U ⊆ R ∧ 4 ≤ S.card-U.card

/-- Proof: `AbelianFour.Stability.Joint.sharp`. -/
def claim_joint_sharp : Prop :=
  ∀ N : ℕ, let T : Finset ((ZMod 3 × ZMod 3) × ℤ) := {((0,0),0),((0,1),0),((1,0),0),((1,1),0)};
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) ∧ T.card = 4 ∧
    ∃ S R : Finset ((ZMod 3 × ZMod 3) × ℤ), (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ N <
    S.card ∧
      ((S ×ˢ T).image fun pair => pair.1+pair.2).card = 2*S.card+1 ∧ 24*(((S ×ˢ T).image fun pair =>
    pair.1+pair.2).card - 2*S.card) < S.card ∧
      R ⊆ S ∧ R.Nonempty ∧ S.card-R.card = 4 ∧ ((R ×ˢ T).image fun pair => pair.1+pair.2).card =
    2*R.card ∧
      ∀ U : Finset ((ZMod 3 × ZMod 3) × ℤ), U ⊆ S → ((U ×ˢ T).image fun pair => pair.1+pair.2).card
    = 2*U.card → U ⊆ R ∧ 4 ≤ S.card-U.card

/-- Proof: `AbelianFour.Stability.Joint.empty_boundary`. -/
def claim_joint_empty_boundary : Prop :=
  let S : Finset ((ZMod 3 × ZMod 3) × ℤ) := ∅;
    let T : Finset ((ZMod 3 × ZMod 3) × ℤ) := {((0,0),0),((0,1),0),((1,0),0),((1,1),0)};
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧
    y=z) ∧ T.card = 4 ∧
    24*(((S ×ˢ T).image fun pair => pair.1+pair.2).card - 2*S.card) = S.card ∧ ¬ ∃ R : Finset ((ZMod
    3 × ZMod 3) × ℤ), R ⊆ S ∧ R.Nonempty

/-- Proof: `AbelianFour.Stability.Recognition.Checked.singleton_bound`. -/
def claim_recognition_singleton_bound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    2*S.card ≤ ((S ×ˢ T).image fun p => p.1+p.2).card ∧ (((S ×ˢ T).image fun p => p.1+p.2).filter
    fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1).card ≤ 4*(((S ×ˢ T).image fun p =>
    p.1+p.2).card-2*S.card)

/-- Proof: `AbelianFour.Stability.Recognition.Checked.outside`. -/
def claim_recognition_outside : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)) →
    S.card ≤ 5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p =>
    p.1+p.2=z).card = 1).card

/-- Proof: `AbelianFour.Stability.Recognition.Checked.square_pass`. -/
def claim_recognition_square_pass : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    ∀ t a b : G, T = {t,t+a,t+b,t+a+b} → (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0) →
    let R := (AbelianFour.Stability.Recognition.survivors S T);
      R ⊆ S ∧ (∀ x : G, x ∈ R ↔ x ∈ S ∧ ∀ i ∈ T, x+i ∉ (((S ×ˢ T).image fun p => p.1+p.2).filter fun
    z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1)) ∧
      (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧ ({z+a,z-a,z+b,z-b} : Finset G)
    ⊆ S) ∧
      S.card-R.card ≤ (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p =>
    p.1+p.2=z).card = 1).card ∧
      ((R ×ˢ T).image fun p => p.1+p.2).card = 2*R.card ∧
      (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card → U ⊆ R) ∧
      (∀ x ∈ R, ∃ z : G, (x-z=a ∨ x-z= -a ∨ x-z=b ∨ x-z= -b) ∧
        ∀ y : G, (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z=
    -a-b) → (y ∈ R ↔ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b))) ∧
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
          (x+z-(y+y)=0 ∨ (x+z-(y+y)=a ∨ x+z-(y+y)= -a ∨ x+z-(y+y)=b ∨ x+z-(y+y)= -b) ∨ x+z-(y+y)=a+b
    ∨ x+z-(y+y)=a-b ∨ x+z-(y+y)= -a+b ∨ x+z-(y+y)= -a-b) →
          (x-y=0 ∨ (x-y=a ∨ x-y= -a ∨ x-y=b ∨ x-y= -b) ∨ x-y=a+b ∨ x-y=a-b ∨ x-y= -a+b ∨ x-y= -a-b)
    ∧ (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b))

/-- Proof: `AbelianFour.Stability.Recognition.Checked.trigger`. -/
def claim_recognition_trigger : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card
    = 1).card < S.card ∨ 20*(((S ×ˢ T).image fun p => p.1+p.2).card-2*S.card) < S.card) →
    let R := (AbelianFour.Stability.Recognition.survivors S T);
      5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card
    = 1).card < S.card ∧ R.Nonempty ∧
      ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0) ∧ R
    ⊆ S ∧
      S.card-R.card ≤ (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p =>
    p.1+p.2=z).card = 1).card ∧
      ((R ×ˢ T).image fun p => p.1+p.2).card = 2*R.card ∧
      (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card → U ⊆ R) ∧
      (∀ x ∈ R, ∃ z : G, (x-z=a ∨ x-z= -a ∨ x-z=b ∨ x-z= -b) ∧
        ∀ y : G, (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z=
    -a-b) → (y ∈ R ↔ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b))) ∧
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
          (x+z-(y+y)=0 ∨ (x+z-(y+y)=a ∨ x+z-(y+y)= -a ∨ x+z-(y+y)=b ∨ x+z-(y+y)= -b) ∨ x+z-(y+y)=a+b
    ∨ x+z-(y+y)=a-b ∨ x+z-(y+y)= -a+b ∨ x+z-(y+y)= -a-b) →
          (x-y=0 ∨ (x-y=a ∨ x-y= -a ∨ x-y=b ∨ x-y= -b) ∨ x-y=a+b ∨ x-y=a-b ∨ x-y= -a+b ∨ x-y= -a-b)
    ∧ (y-z=0 ∨ (y-z=a ∨ y-z= -a ∨ y-z=b ∨ y-z= -b) ∨ y-z=a+b ∨ y-z=a-b ∨ y-z= -a+b ∨ y-z= -a-b))

/-- Proof: `AbelianFour.Stability.Recognition.Checked.excess_trigger`. -/
def claim_recognition_excess_trigger : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    20*(((S ×ˢ T).image fun p => p.1+p.2).card-2*S.card) < S.card →
    T.card = 4 ∧ 5*(((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p =>
    p.1+p.2=z).card = 1).card < S.card ∧ (AbelianFour.Stability.Recognition.survivors S T).Nonempty
    ∧ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)

/-- Proof: `AbelianFour.Stability.Recognition.Checked.no_singletons`. -/
def claim_recognition_no_singletons : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    T.card = 4 →
    (((S ×ˢ T).image fun p => p.1+p.2).card = 2*S.card ↔ (((S ×ˢ T).image fun p => p.1+p.2).filter
    fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1) = ∅)

/-- Proof: `AbelianFour.Stability.Recognition.Checked.loss`. -/
def claim_recognition_loss : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    S.card-(AbelianFour.Stability.Recognition.survivors S T).card ≤ (((S ×ˢ T).image fun p =>
    p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1).card

/-- Proof: `AbelianFour.Stability.Recognition.Checked.test_correct`. -/
def claim_recognition_test_correct : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G),
    AbelianFour.Stability.Recognition.squareTest T = true ↔ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a
    ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a=0 ∧ b+b+b=0)

/-- Proof: `AbelianFour.Stability.Recognition.Checked.recovery`. -/
def claim_recognition_recovery : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) →
    4 ≤ T.card →
    let R := (AbelianFour.Stability.Recognition.recover S T);
      R ⊆ S ∧ ((R ×ˢ T).image fun p => p.1+p.2).card = 2*R.card ∧
      (∀ U : Finset G, U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card → U ⊆ R) ∧
      ∀ x : G, x ∈ R ↔ x ∈ S ∧ (∃ t a b : G, T = {t,t+a,t+b,t+a+b} ∧ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b
    ∧ a+a+a=0 ∧ b+b+b=0)) ∧ ∀ i ∈ T, x+i ∉ (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ
    T).filter fun p => p.1+p.2=z).card = 1)

/-- Proof: `AbelianFour.Stability.Recognition.Checked.empty_board`. -/
def claim_recognition_empty_board : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G),
    let S : Finset G := ∅;
      ((S ×ˢ T).image fun p => p.1+p.2).card = 2*S.card ∧ 5*(((S ×ˢ T).image fun p =>
    p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1).card = S.card ∧
      20*(((S ×ˢ T).image fun p => p.1+p.2).card-2*S.card) = S.card ∧
    (AbelianFour.Stability.Recognition.survivors S T) = ∅ ∧
    (AbelianFour.Stability.Recognition.recover S T) = ∅ ∧
      ¬ ∃ R : Finset G, R ⊆ S ∧ R.Nonempty

/-- Proof: `AbelianFour.Stability.Recognition.exact_family`. -/
def claim_recognition_exact_family : Prop :=
  ∀ r : ℕ, let S := AbelianFour.Stability.Recognition.board r; let T :=
    AbelianFour.Stability.Recognition.Q;
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧
    y=z) ∧ T.card = 4 ∧
    S.card = 4*(r+1) ∧ ((S ×ˢ T).image fun p => p.1+p.2).card = 8*r+9 ∧
    (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card =
    1).card = 4 ∧ (AbelianFour.Stability.Recognition.survivors S T) =
    (AbelianFour.Stability.Recognition.tower r) ∧ (AbelianFour.Stability.Recognition.recover S T) =
    (AbelianFour.Stability.Recognition.tower r) ∧
    (AbelianFour.Stability.Recognition.tower r).card = 4*r ∧
    (((AbelianFour.Stability.Recognition.tower r) ×ˢ T).image fun p => p.1+p.2).card =
    2*(AbelianFour.Stability.Recognition.tower r).card ∧
    ∀ U : Finset ((ZMod 3 × ZMod 3) × ℤ), U ⊆ S → ((U ×ˢ T).image fun p => p.1+p.2).card = 2*U.card
    → U ⊆ (AbelianFour.Stability.Recognition.tower r) ∧
    (((S ×ˢ T).image fun p => p.1+p.2).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card =
    1).card ≤ S.card-U.card

/-- Proof: `AbelianFour.Stability.Recognition.twenty_four`. -/
def claim_recognition_twenty_four : Prop :=
  let S := AbelianFour.Stability.Recognition.board 5;
    AbelianTriple.Free S ∧ AbelianTriple.Free AbelianFour.Stability.Recognition.Q ∧
    AbelianFour.Stability.Recognition.Q.card = 4 ∧
    S.card = 24 ∧ (AbelianTriple.sums S AbelianFour.Stability.Recognition.Q).card = 49 ∧
    (AbelianFour.Stability.Recognition.singles S AbelianFour.Stability.Recognition.Q).card = 4 ∧
    (AbelianFour.Stability.Recognition.recover S AbelianFour.Stability.Recognition.Q) =
    (AbelianFour.Stability.Recognition.tower 5) ∧ (AbelianFour.Stability.Recognition.recover S
    AbelianFour.Stability.Recognition.Q).card = 20 ∧
    5*(AbelianFour.Stability.Recognition.singles S AbelianFour.Stability.Recognition.Q).card <
    S.card ∧ 20*((AbelianTriple.sums S AbelianFour.Stability.Recognition.Q).card-2*S.card) < S.card
    ∧ 6*(AbelianFour.Stability.Recognition.singles S AbelianFour.Stability.Recognition.Q).card =
    S.card ∧ 24*((AbelianTriple.sums S AbelianFour.Stability.Recognition.Q).card-2*S.card) = S.card

/-- Proof: `AbelianFour.Stability.Recognition.twenty`. -/
def claim_recognition_twenty : Prop :=
  let S := AbelianFour.Stability.Recognition.board 4;
    AbelianTriple.Free S ∧ AbelianTriple.Free AbelianFour.Stability.Recognition.Q ∧
    AbelianFour.Stability.Recognition.Q.card = 4 ∧
    S.card = 20 ∧ (AbelianTriple.sums S AbelianFour.Stability.Recognition.Q).card = 41 ∧
    5*(AbelianFour.Stability.Recognition.singles S AbelianFour.Stability.Recognition.Q).card =
    S.card ∧ 20*((AbelianTriple.sums S AbelianFour.Stability.Recognition.Q).card-2*S.card) = S.card
    ∧ (AbelianFour.Stability.Recognition.recover S AbelianFour.Stability.Recognition.Q).card = 16

/-- Proof: `AbelianFour.Stability.Recognition.filter_alone`. -/
def claim_recognition_filter_alone : Prop :=
  let S : Finset ℤ := {-88,-7,1,2,102}; let T : Finset ℤ := {0,1,10,100};
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧ (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧
    y=z) ∧ T.card = 4 ∧ AbelianFour.Stability.Recognition.squareTest T = false ∧
    (AbelianFour.Stability.Recognition.survivors S T) = {2} ∧
    (((AbelianFour.Stability.Recognition.survivors S T) ×ˢ T).image fun p => p.1+p.2).card = 4 ∧
    (AbelianFour.Stability.Recognition.recover S T) = ∅

end RefereeStatement
