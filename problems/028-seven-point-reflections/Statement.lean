import Seven
import AllCaps
import Ends
import Comparisons
import CapControls
import CheckInputs

/-!
# Problem 028 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Seven.minimum`. -/
def claim_sharp_minimum : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → 33 ≤ (((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card ∧ ((((A) ×ˢ (A)).image fun ij => 2 * ij.1 -
    ij.2).card = 33 ↔ ∃ v h : ℤ, h ≠ 0 ∧ (A = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun z : ℤ => v +
    h*z) ∨ A = ({0,1,3,7,9,10,12} : Finset ℤ).image (fun z : ℤ => v + h*z)))

/-- Proof: `Seven.inverse`. -/
def claim_joint_minimum_profile : Prop :=
  ∀ {A : Finset ℤ}, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → (((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ 33 → ((∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,4,9,10,12} :
    Finset ℤ).image (fun z : ℤ => v + h*z)) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card =
    33 ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) ∧ ∃ i
    ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card = 27)) ∨ ((∃ v h : ℤ, h
    ≠ 0 ∧ A = ({0,1,3,7,9,10,12} : Finset ℤ).image (fun z : ℤ => v + h*z)) ∧ (((A) ×ˢ (A)).image fun
    ij => 2 * ij.1 - ij.2).card = 33 ∧ ((∀ i ∈ A, 26 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij =>
    2 * ij.1 - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 -
    ij.2).card = 26))

/-- Proof: `Seven.separate_families`. -/
def claim_distinct_families : Prop :=
  ∀ {A : Finset ℤ}, (∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun z : ℤ => v +
    h*z)) → (∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,7,9,10,12} : Finset ℤ).image (fun z : ℤ => v + h*z)) →
    False

/-- Proof: `Seven.loss`. -/
def claim_loss_exception : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → ((∀ i ∈ A, (((A)
    ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card < (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2
    * ij.1 - ij.2).card + 7) ↔ (∃ v h : ℤ, h ≠ 0 ∧ A = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun z :
    ℤ => v + h*z)))

/-- Proof: `Seven.deletion`. -/
def claim_physical_erasures : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → ((((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ 34 → ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image
    fun ij => 2 * ij.1 - ij.2).card ≤ 27) ∧ ((((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ≤
    35 → ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card ≤ 28)

/-- Proof: `Seven.thresholds`. -/
def claim_critical_inputs : Prop :=
  ∀ M : ℕ, ((∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → ((((A)
    ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ M → ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image
    fun ij => 2 * ij.1 - ij.2).card ≤ 27)) ↔ M ≤ 34) ∧ ((∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y
    ∈ A, ∀ z ∈ A, x + z = 2*y → x = y) → ((((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ M →
    ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card ≤ 28)) ↔ M ≤ 35)

/-- Proof: `Seven.table`. -/
def claim_optimal_caps : Prop :=
  ∀ m b : ℕ, 33 ≤ m → m ≤ 36 → ((∀ A : Finset ℤ, A.card = 7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z =
    2*y → x = y) → ((((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ m → ∃ i ∈ A, (((A.erase i)
    ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card ≤ b)) ↔ max 27 (m - 7) ≤ b)

/-- Proof: `SurviveSeven.total`. -/
def claim_deletion_average : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → (∑ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 -
    ij.2).card) ≤ 105 + 3 * (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card

/-- Proof: `SurviveSeven.high`. -/
def claim_large_score : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → 37 ≤ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card → ∃ i ∈ A,
    (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card + 7 ≤ (((A) ×ˢ (A)).image
    fun ij => 2 * ij.1 - ij.2).card

/-- Proof: `Seven.exampleP`. -/
def claim_witness_examplep : Prop :=
  (let L : List ℤ := [0,1,3,4,9,10,12]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 33 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [28,27,28,29,27,28,27] ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    27))

/-- Proof: `Seven.exampleQ`. -/
def claim_witness_exampleq : Prop :=
  (let L : List ℤ := [0,1,3,7,9,10,12]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 33 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [27,28,28,29,29,26,27] ∧ ((∀ i ∈ A, 26 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    26))

/-- Proof: `Seven.example35`. -/
def claim_witness_example35 : Prop :=
  (let L : List ℤ := [0,2,3,5,11,12,16]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 35 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [29,30,29,30,30,31,28] ∧ ((∀ i ∈ A, 28 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    28))

/-- Proof: `Seven.example36`. -/
def claim_witness_example36 : Prop :=
  (let L : List ℤ := [0,1,3,4,10,11,13]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 36 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [29,30,30,32,29,29,29] ∧ ((∀ i ∈ A, 29 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    29))

/-- Proof: `Seven.backwards`. -/
def claim_witness_backwards : Prop :=
  (let L : List ℤ := [-31,-25,-22,-7,-4,2,5]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀
    z ∈ A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 33 ∧ L.map
    (fun i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [27,28,27,29,28,27,28] ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    27)) ∧ ([-31,-25,-22,-7,-4,2,5] : List ℤ).toFinset = ({0,1,3,4,9,10,12} : Finset ℤ).image (fun x
    : ℤ => 5 + (-3)*x)

/-- Proof: `Seven.exact38`. -/
def claim_exact_38 : Prop :=
  ∀ {A : Finset ℤ}, A.card = 7 → (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i + k = 2*j → i = j) → (((A) ×ˢ
    (A)).image fun ij => 2 * ij.1 - ij.2).card = 38 → ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image
    fun ij => 2 * ij.1 - ij.2).card ≤ 30

/-- Proof: `Seven.average`. -/
def claim_physical_average : Prop :=
  ∀ {A : Finset ℤ}, A.card = 7 → ∃ x ∈ A, 7 * (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card ≤ 105 + 3 * (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ∧ (((A.erase x) ×ˢ
    (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card ≤ 36

/-- Proof: `Seven.allCaps`. -/
def claim_sharp_every_cap : Prop :=
  ∀ m b : ℕ, ((∀ A : Finset ℤ, A.card = 7 → (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i + k = 2*j → i = j) → (((A)
    ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card ≤ m → ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image
    fun ij => 2 * ij.1 - ij.2).card ≤ b) ↔ (if m < 33 then 0 else if m ≤ 34 then 27 else if m = 35
    then 28 else if m = 36 then 29 else if m ≤ 38 then 30 else if m = 39 then 31 else if m ≤ 41 then
    32 else if m ≤ 44 then 33 else if m ≤ 46 then 34 else if m ≤ 48 then 35 else 36) ≤ b)

/-- Proof: `Seven.example37`. -/
def claim_profile_37 : Prop :=
  (let L : List ℤ := [0,1,4,9,11,12,16]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 37 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [30,30,30,32,30,30,30] ∧ ((∀ x ∈ A, 30 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    30))

/-- Proof: `Seven.example38`. -/
def claim_profile_38 : Prop :=
  (let L : List ℤ := [0,2,8,9,20,22,26]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 38 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [31,30,32,30,30,30,31] ∧ ((∀ x ∈ A, 30 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    30))

/-- Proof: `Seven.example39`. -/
def claim_profile_39 : Prop :=
  (let L : List ℤ := [0,2,3,5,13,14,18]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 39 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [31,31,31,32,31,31,31] ∧ ((∀ x ∈ A, 31 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    31))

/-- Proof: `Seven.example40`. -/
def claim_profile_40 : Prop :=
  (let L : List ℤ := [0,2,3,8,10,21,25]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 40 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [32,32,32,32,32,32,32] ∧ ((∀ x ∈ A, 32 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    32))

/-- Proof: `Seven.example42`. -/
def claim_profile_42 : Prop :=
  (let L : List ℤ := [0,2,11,12,26,27,34]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k
    ∈ A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 42 ∧ L.map
    (fun x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [33,33,33,33,33,33,33] ∧ ((∀ x ∈ A, 33 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    33))

/-- Proof: `Seven.example45`. -/
def claim_profile_45 : Prop :=
  (let L : List ℤ := [0,2,7,19,24,26,27]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 45 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [34,34,34,34,34,35,34] ∧ ((∀ x ∈ A, 34 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    34))

/-- Proof: `Seven.example47`. -/
def claim_profile_47 : Prop :=
  (let L : List ℤ := [0,1,5,6,19,20,36]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 47 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [35,35,35,35,35,35,36] ∧ ((∀ x ∈ A, 35 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    35))

/-- Proof: `Seven.example49`. -/
def claim_profile_49 : Prop :=
  (let L : List ℤ := [0,1,4,5,16,17,20]; let A := L.toFinset; A.card = 7 ∧ (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈
    A, i + k = 2*j → i = j) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 49 ∧ L.map (fun
    x => (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card) =
    [36,36,36,36,36,36,36] ∧ ((∀ x ∈ A, 36 ≤ (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ x ∈ A, (((A.erase x) ×ˢ (A.erase x)).image fun ij => 2 * ij.1 - ij.2).card =
    36))

/-- Proof: `Seven.wider_end`. -/
def claim_larger_gap : Prop :=
  ∀ A : Finset ℤ, A.card = 7 → (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i+k=2*j → i=j) → (((A) ×ˢ (A)).image fun
    t => 2*t.1-t.2).card ≤ 33 → ∃ i ∈ A, ∃ j ∈ A.erase i, ∃ u ∈ A, ∃ v ∈ A.erase u, ((((∀ z ∈ A, z ≤
    i) ∧ (∀ z ∈ A.erase i, z ≤ j)) ∧ ((∀ z ∈ A, u ≤ z) ∧ (∀ z ∈ A.erase u, v ≤ z))) ∨ (((∀ z ∈ A, i
    ≤ z) ∧ (∀ z ∈ A.erase i, j ≤ z)) ∧ ((∀ z ∈ A, z ≤ u) ∧ (∀ z ∈ A.erase u, z ≤ v)))) ∧ i-j=2*(v-u)
    ∧ (((A.erase i) ×ˢ (A.erase i)).image fun t => 2*t.1-t.2).card = 27 ∧ ((((A.erase i).erase j) ×ˢ
    ((A.erase i).erase j)).image fun t => 2*t.1-t.2).card ≤ 20

/-- Proof: `Seven.pair_floor`. -/
def claim_all_five_subsets : Prop :=
  ∀ x ∈ ({0,1,3,4,9,10,12} : Finset ℤ), ∀ y ∈ ({0,1,3,4,9,10,12} : Finset ℤ).erase x, 20 ≤
    ((((({0,1,3,4,9,10,12} : Finset ℤ).erase x).erase y) ×ˢ ((({0,1,3,4,9,10,12} : Finset ℤ).erase
    x).erase y)).image fun t => 2*t.1-t.2).card

/-- Proof: `Seven.two_sharp`. -/
def claim_arbitrary_chain : Prop :=
  ∀ a b : ℕ, ((∀ A : Finset ℤ, A.card = 7 → (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i+k=2*j → i=j) → (((A) ×ˢ
    (A)).image fun t => 2*t.1-t.2).card ≤ 33 → ∃ x ∈ A, ∃ y ∈ A.erase x, (((A.erase x) ×ˢ (A.erase
    x)).image fun t => 2*t.1-t.2).card ≤ a ∧ ((((A.erase x).erase y) ×ˢ ((A.erase x).erase y)).image
    fun t => 2*t.1-t.2).card ≤ b) ↔ 27 ≤ a ∧ 20 ≤ b)

/-- Proof: `Seven.opposite_end`. -/
def claim_orientation_control : Prop :=
  (((({0,1,3,4,9,10,12} : Finset ℤ).erase 0) ×ˢ (({0,1,3,4,9,10,12} : Finset ℤ).erase 0)).image fun
    t => 2*t.1-t.2).card = 28 ∧ ((((({0,1,3,4,9,10,12} : Finset ℤ).erase 0).erase 1) ×ˢ
    ((({0,1,3,4,9,10,12} : Finset ℤ).erase 0).erase 1)).image fun t => 2*t.1-t.2).card = 21 ∧
    ((((({0,1,3,4,9,10,12} : Finset ℤ).erase 12).erase 10) ×ˢ ((({0,1,3,4,9,10,12} : Finset ℤ).erase
    12).erase 10)).image fun t => 2*t.1-t.2).card = 20 ∧ ((((({0,1,3,7,9,10,12} : Finset ℤ).erase
    12).erase 10) ×ˢ ((({0,1,3,7,9,10,12} : Finset ℤ).erase 12).erase 10)).image fun t =>
    2*t.1-t.2).card = 19

/-- Proof: `Seven.sameDiameter`. -/
def claim_same_diameter : Prop :=
  (let L : List ℤ := [0,1,3,4,9,11,12]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 35 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [29,29,30,29,30,28,27] ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    27))

/-- Proof: `Seven.endpointFailure`. -/
def claim_endpoint_failure : Prop :=
  (let L : List ℤ := [0,3,4,10,12,13,18]; let A := L.toFinset; A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈
    A, x + z = 2*y → x = y) ∧ (((A) ×ˢ (A)).image fun ij => 2 * ij.1 - ij.2).card = 35 ∧ L.map (fun
    i => (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card) =
    [30,27,29,30,29,27,30] ∧ ((∀ i ∈ A, 27 ≤ (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1
    - ij.2).card) ∧ ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun ij => 2 * ij.1 - ij.2).card =
    27))

end RefereeStatement
