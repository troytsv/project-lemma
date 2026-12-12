import Applications47
import Transport22

/-!
# Problem 022 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Stars15.Inverse.mass_max`. -/
def claim_fractional_maximum_attained : Prop :=
  IsGreatest {m : ℝ | ∃ (A : Finset (Finset (Fin 15))) (W : Finset (Fin 15) → ℝ),
    (∀ e ∈ A, ∀ f ∈ A, (e ∩ f).Nonempty) ∧
    (∀ e ∈ A, 0 ≤ W e) ∧
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) ≤ 1) ∧
    (∑ e ∈ A, W e) = m} (27 / 8 : ℝ)

/-- Proof: `Stars15.Inverse.fractional`. -/
def claim_fractional_upper_bound : Prop :=
  ∀ (A : Finset (Finset (Fin 15))) (W : Finset (Fin 15) → ℝ),
    (∀ e ∈ A, ∀ f ∈ A, (e ∩ f).Nonempty) →
    (∀ e ∈ A, 0 ≤ W e) →
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) ≤ 1) →
    (∑ e ∈ A, W e) ≤ (27 / 8 : ℝ)

/-- Proof: `Stars15.Inverse.classify`. -/
def claim_positive_support_partition_and_margins : Prop :=
  ∀ (A : Finset (Finset (Fin 15))) (W : Finset (Fin 15) → ℝ),
    (∀ e ∈ A, ∀ f ∈ A, (e ∩ f).Nonempty) →
    (∀ e ∈ A, 0 < W e) →
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) ≤ 24) →
    81 ≤ (∑ e ∈ A, W e) →
    let points := A.filter (fun e => e.card = 4)
    let used := (Finset.univ : Finset (Fin 15)).filter (fun i => 0 < (points.filter (fun e => i ∈
    e)).card)
    let extra := (Finset.univ : Finset (Fin 15)) \ used
    let large := A.filter (fun e => 4 < e.card)
    let rows := large.image (fun e => e ∩ used)
    (∑ e ∈ A, W e) = 81 ∧
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) = 24) ∧
    (∀ e ∈ A, 4 ≤ e.card) ∧
    points.card = 9 ∧ used.card = 12 ∧ extra.card = 3 ∧
    (∀ i ∈ used, (points.filter (fun e => i ∈ e)).card = 3) ∧
    (∀ e ∈ points, W e = 5) ∧
    (∀ e ∈ points, ∀ f ∈ A, e ≠ f → (e ∩ f).card = 1) ∧
    rows.card = 4 ∧
    (rows.biUnion (fun row => row) = used ∧
      ∀ r ∈ rows, ∀ t ∈ rows, r ≠ t → Disjoint r t) ∧
    (∀ r ∈ rows, r.card = 3) ∧
    (∀ e ∈ large, ∃ r ∈ rows, ∃ i ∈ extra, e = r ∪ (extra.erase i)) ∧
    (∀ r ∈ rows, (∑ e ∈ large.filter (fun e => e ∩ used = r), W e) = 9) ∧
    (∀ i ∈ extra, (∑ e ∈ large.filter (fun e => i ∉ e), W e) = 12)

/-- Proof: `Stars15.Inverse.maximum`. -/
def claim_pair_cover_upper_bound : Prop :=
  ∀ (k v : ℕ), 2 ≤ v → 0 < k →
    ∀ blocks : Fin 15 → Finset (Fin v),
    (∀ i : Fin 15, (blocks i).card ≤ k) →
    (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ blocks i ∧ y ∈ blocks i) →
    8 * v ≤ 27 * k

/-- Proof: `Stars15.Inverse.divisible`. -/
def claim_exact_ratio_divisibility : Prop :=
  ∀ (v k : ℕ), 2 ≤ v → 0 < k → 8 * v = 27 * k →
    ((∃ blocks : Fin 15 → Finset (Fin v),
      (∀ i : Fin 15, (blocks i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ blocks i ∧ y ∈ blocks i)) ↔ 24 ∣ k)

/-- Proof: `Stars15.Inverse.build`. -/
def claim_construction_from_capacity_27 : Prop :=
  ∀ k : ℕ, 27 ≤ k →
    ∃ blocks : Fin 15 → Finset (Fin (max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24+1)))),
      (∀ i : Fin 15, (blocks i).card ≤ k) ∧
      (∀ x y : Fin (max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24+1))),
        x ≠ y → ∃ i : Fin 15, x ∈ blocks i ∧ y ∈ blocks i)

/-- Proof: `Stars15.Envelope.sparse_rule`. -/
def claim_sparse_rule : Prop :=
  ∀ (S : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ),
    (∀ P ∈ S, ∀ Q ∈ S, (P ∩ Q).Nonempty) →
    (∀ P ∈ S, 0 < w P) →
    (∀ i : Fin 15, (∑ P ∈ S.filter (fun P => i ∈ P), w P) ≤ 93/4) →
    78 ≤ (∑ P ∈ S, w P) →
    S.card ≤ 15 →
    (S.card = 15 → ∀ i : Fin 15, (∑ P ∈ S.filter (fun P => i ∈ P), w P) = 93/4) →
    ∃ R : Finset (Finset (Fin 15)), R ⊆ S ∧ R.card = 9 ∧
      (∀ P ∈ R, P.card = 4) ∧
      (∀ P ∈ R, ∀ Q ∈ R, P ≠ Q → (P ∩ Q).card = 1)

/-- Proof: `Stars15.Envelope.maximum47`. -/
def claim_maximum_47 : Prop :=
  ∀ (k : ℕ), 27 ≤ k →
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v),
      (∀ i : Fin 15, (B i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i : Fin 15, x ∈ B i ∧ y ∈ B i)}
      (let a := 5*k/24
       max (3*k + 9*a/5) (4*k - 3*(a+1)))

/-- Proof: `PairRows.feasible16`. -/
def claim_row_cover : Prop :=
  ∀ k v : ℕ, v + (if k%16 ∈ ({1,7,8} : Finset ℕ) then 2 else if k%16 ∈ ({0,4,6,9,10} : Finset ℕ)
    then 0 else 1) ≤ 55*k/16 → ∃ F : Fin 16 → Finset (Fin v), (∀ j, (F j).card ≤ k) ∧ (∀ p q : Fin
    v, p ≠ q → ∃ j, p ∈ F j ∧ q ∈ F j)

/-- Proof: `PairRows.multiples`. -/
def claim_exact_multiples : Prop :=
  ∀ t : ℕ, 1 ≤ t → IsLeast {m : ℕ | ∃ F : Fin m → Finset (Fin (55*t)), (∀ j, (F j).card = 16*t) ∧ (∀
    p q : Fin (55*t), p ≠ q → ∃ j, p ∈ F j ∧ q ∈ F j)} 16

/-- Proof: `PairRows.band47`. -/
def claim_exact_band : Prop :=
  ∀ k v b : ℕ, 27 ≤ k → 13*k < 4*v → v + (if k%16 ∈ ({1,7,8} : Finset ℕ) then 2 else if k%16 ∈
    ({0,4,6,9,10} : Finset ℕ) then 0 else 1) ≤ 55*k/16 →
  (IsLeast {m : ℕ | ∃ F : Fin m → Finset (Fin (v)), (∀ j, (F j).card = k) ∧ (∀ p q : Fin (v), p ≠ q
    → ∃ j, p ∈ F j ∧ q ∈ F j)} b ↔ b = (if v ≤ (23*k/7 - if k%21 ∈ ({1,2,6,7,11,14,15,18,19} :
    Finset ℕ) then 1 else 0) then 14 else if v ≤ (max (3*k+9*(5*k/24)/5) (4*k-3*(5*k/24+1))) then 15
    else 16))

/-- Proof: `PairRows.boundary27`. -/
def claim_first_capacity : Prop :=
  27*27/8 = (91 : ℕ) ∧ (max (3*27+9*(5*27/24)/5) (4*27-3*(5*27/24+1))) = 90 ∧
  IsLeast {m : ℕ | ∃ F : Fin m → Finset (Fin (90)), (∀ j, (F j).card = 27) ∧ (∀ p q : Fin (90), p ≠
    q → ∃ j, p ∈ F j ∧ q ∈ F j)} 15 ∧
  IsLeast {m : ℕ | ∃ F : Fin m → Finset (Fin (91)), (∀ j, (F j).card = 27) ∧ (∀ p q : Fin (91), p ≠
    q → ∃ j, p ∈ F j ∧ q ∈ F j)} 16

/-- Proof: `Spokes15.spoke_injective`. -/
def claim_distinct_spokes : Prop :=
  ∀ n : ℕ, Function.Injective (fun x : Fin n => ({none, some x} : (Finset (Option (Fin n)))))

/-- Proof: `Spokes15.minimum_exists`. -/
def claim_least_exists : Prop :=
  ∀ {m n : ℕ} (S : (Fin m → Finset (Finset (Option (Fin n))))), ∃ r, IsLeast {r : ℕ | (∀ i, S i = ∅)
    ∨ ∃ f : (Finset (Option (Fin n))) → Fin r, (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩ g).Nonempty
    → f e ≠ f g)} r

/-- Proof: `Spokes15.used`. -/
def claim_classes_are_used : Prop :=
  ∀ {m n v : ℕ} (S : (Fin m → Finset (Finset (Option (Fin n))))) (f : (Finset (Option (Fin n))) →
    Fin v), (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g) → IsLeast {r : ℕ | (∀
    i, S i = ∅) ∨ ∃ f : (Finset (Option (Fin n))) → Fin r, (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩
    g).Nonempty → f e ≠ f g)} v → ∀ x : Fin v, ∃ i, ∃ e ∈ S i, f e = x

/-- Proof: `Spokes15.joint`. -/
def claim_colours_meet_on_distinct_edges : Prop :=
  ∀ {m n v : ℕ} (S : (Fin m → Finset (Finset (Option (Fin n))))) (f : (Finset (Option (Fin n))) →
    Fin v), (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g) → IsLeast {r : ℕ | (∀
    i, S i = ∅) ∨ ∃ f : (Finset (Option (Fin n))) → Fin r, (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩
    g).Nonempty → f e ≠ f g)} v → ∀ x y : Fin v, x ≠ y → ∃ i, ∃ e ∈ S i, ∃ g ∈ S i, e ≠ g ∧ f e = x
    ∧ f g = y

/-- Proof: `Spokes15.equivalent`. -/
def claim_finite_colouring_equivalence : Prop :=
  ∀ m k v : ℕ, 2 ≤ v → ((∃ n : ℕ, ∃ S : (Fin m → Finset (Finset (Option (Fin n)))), ((∀ i, ∀ e ∈ S
    i, ∃ x : Fin n, e = {none, some x}) ∧ (∀ x : Fin n, ∃ i, {none, some x} ∈ S i)) ∧ (∀ i, (S
    i).card ≤ k) ∧ IsLeast {r : ℕ | (∀ i, S i = ∅) ∨ ∃ f : (Finset (Option (Fin n))) → Fin r, (∀ j,
    ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g)} v) ↔ ∃ F : Fin m → Finset (Fin v),
    (∀ j, (F j).card ≤ k) ∧ (∀ p q : Fin v, p ≠ q → ∃ j, p ∈ F j ∧ q ∈ F j))

/-- Proof: `Spokes15.maximum47`. -/
def claim_star_extremum : Prop :=
  ∀ k : ℕ, 27 ≤ k → IsGreatest {v : ℕ | ∃ n : ℕ, ∃ S : (Fin 15 → Finset (Finset (Option (Fin n)))),
    ((∀ i, ∀ e ∈ S i, ∃ x : Fin n, e = {none, some x}) ∧ (∀ x : Fin n, ∃ i, {none, some x} ∈ S i)) ∧
    (∀ i, (S i).card ≤ k) ∧ IsLeast {r : ℕ | (∀ i, S i = ∅) ∨ ∃ f : (Finset (Option (Fin n))) → Fin
    r, (∀ j, ∀ e ∈ S j, ∀ g ∈ S j, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g)} v} (max (3*k+9*(5*k/24)/5)
    (4*k-3*(5*k/24+1)))

/-- Proof: `Stars15.Envelope.four_types`. -/
def claim_arbitrary_support : Prop :=
  ∀ (A : Finset (Finset (Fin 15))) (W : Finset (Fin 15) → ℝ),
    (∀ e ∈ A, ∀ f ∈ A, (e ∩ f).Nonempty) →
    (∀ e ∈ A, 0 < W e) →
    (∀ i : Fin 15, (∑ e ∈ A.filter (fun e => i ∈ e), W e) ≤ 93 / 4) →
    78 ≤ (∑ e ∈ A, W e) →
    (A.filter (fun e => e.card = 4)).card ≤ 9

/-- Proof: `Stars15.Grid.converse`. -/
def claim_all_real_arrays : Prop :=
  ∀ A : Fin 4 → Fin 3 → ℝ,
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j, A i j) = 9) →
    (∀ j, (∑ i, A i j) = 12) →
    let P : (Fin 3 × Fin 3) → Finset (Fin 15) := fun xy =>
      {Fin.ofNat 15 (3*0 + xy.1.val), Fin.ofNat 15 (3*1 + xy.2.val),
       Fin.ofNat 15 (3*2 + (xy.1 + xy.2).val), Fin.ofNat 15 (3*3 + (xy.1 - xy.2).val)}
    let Q : (Fin 4 × Fin 3) → Finset (Fin 15) := fun ij =>
      {Fin.ofNat 15 (3*ij.1.val + 0), Fin.ofNat 15 (3*ij.1.val + 1),
       Fin.ofNat 15 (3*ij.1.val + 2), Fin.ofNat 15 (12 + (ij.2 + 1).val),
       Fin.ofNat 15 (12 + (ij.2 + 2).val)}
    ∃ (S : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ),
      (∀ e, e ∈ S ↔ (∃ a, e = P a) ∨ (∃ b, 0 < A b.1 b.2 ∧ e = Q b)) ∧
      (∀ a, w (P a) = 5) ∧ (∀ b, w (Q b) = A b.1 b.2) ∧
      (∀ e ∉ S, w e = 0) ∧ (∀ e ∈ S, 0 < w e) ∧
      (∀ e ∈ S, ∀ f ∈ S, (e ∩ f).Nonempty) ∧
      (∑ e ∈ S, w e) = 81 ∧
      (∀ x : Fin 15, (∑ e ∈ S.filter (fun e => x ∈ e), w e) = 24)

/-- Proof: `Stars15.Grid.distinct`. -/
def claim_grid_injective : Prop :=
  let P : (Fin 3 × Fin 3) → Finset (Fin 15) := fun xy =>
      {Fin.ofNat 15 (3*0 + xy.1.val), Fin.ofNat 15 (3*1 + xy.2.val),
       Fin.ofNat 15 (3*2 + (xy.1 + xy.2).val), Fin.ofNat 15 (3*3 + (xy.1 - xy.2).val)}
    let Q : (Fin 4 × Fin 3) → Finset (Fin 15) := fun ij =>
      {Fin.ofNat 15 (3*ij.1.val + 0), Fin.ofNat 15 (3*ij.1.val + 1),
       Fin.ofNat 15 (3*ij.1.val + 2), Fin.ofNat 15 (12 + (ij.2 + 1).val),
       Fin.ofNat 15 (12 + (ij.2 + 2).val)}
    let E : ((Fin 3 × Fin 3) ⊕ (Fin 4 × Fin 3)) → Finset (Fin 15) := Sum.elim P Q
    ∀ i j, E i = E j → i = j

/-- Proof: `Stars15.Grid.meet`. -/
def claim_grid_meet : Prop :=
  let P : (Fin 3 × Fin 3) → Finset (Fin 15) := fun xy =>
      {Fin.ofNat 15 (3*0 + xy.1.val), Fin.ofNat 15 (3*1 + xy.2.val),
       Fin.ofNat 15 (3*2 + (xy.1 + xy.2).val), Fin.ofNat 15 (3*3 + (xy.1 - xy.2).val)}
    let Q : (Fin 4 × Fin 3) → Finset (Fin 15) := fun ij =>
      {Fin.ofNat 15 (3*ij.1.val + 0), Fin.ofNat 15 (3*ij.1.val + 1),
       Fin.ofNat 15 (3*ij.1.val + 2), Fin.ofNat 15 (12 + (ij.2 + 1).val),
       Fin.ofNat 15 (12 + (ij.2 + 2).val)}
    let E : ((Fin 3 × Fin 3) ⊕ (Fin 4 × Fin 3)) → Finset (Fin 15) := Sum.elim P Q
    ∀ i j, (E i ∩ E j).Nonempty

/-- Proof: `Stars15.Grid.point_size`. -/
def claim_point_four : Prop :=
  let P : (Fin 3 × Fin 3) → Finset (Fin 15) := fun xy =>
      {Fin.ofNat 15 (3*0 + xy.1.val), Fin.ofNat 15 (3*1 + xy.2.val),
       Fin.ofNat 15 (3*2 + (xy.1 + xy.2).val), Fin.ofNat 15 (3*3 + (xy.1 - xy.2).val)}
    ∀ a, (P a).card = 4

/-- Proof: `Stars15.Grid.cell_size`. -/
def claim_omitting_five : Prop :=
  let Q : (Fin 4 × Fin 3) → Finset (Fin 15) := fun ij =>
      {Fin.ofNat 15 (3*ij.1.val + 0), Fin.ofNat 15 (3*ij.1.val + 1),
       Fin.ofNat 15 (3*ij.1.val + 2), Fin.ofNat 15 (12 + (ij.2 + 1).val),
       Fin.ofNat 15 (12 + (ij.2 + 2).val)}
    ∀ b, (Q b).card = 5

/-- Proof: `Stars15.Grid.necessity`. -/
def claim_grid_necessity : Prop :=
  ∀ (A : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ),
    (∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) →
    (∀ p ∈ A, 0 ≤ w p) →
    (∀ x : Fin 15, (∑ p ∈ A.filter (fun p => x ∈ p), w p) ≤ 24) →
    (∑ p ∈ A, w p) = 81 →
    let S := A.filter (fun p => 0 < w p)
    let W : Finset (Fin 15) → ℝ := fun p => if p ∈ A then w p else 0
    ∃ (σ : Equiv.Perm (Fin 15)) (B : Fin 4 → Fin 3 → ℝ),
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, (∑ j, B i j) = 9) ∧
      (∀ j, (∑ i, B i j) = 12) ∧
      let P : Fin 3 × Fin 3 → Finset (Fin 15) := fun u =>
        {Fin.ofNat 15 (0 + u.1.val), Fin.ofNat 15 (3 + u.2.val),
         Fin.ofNat 15 (6 + (u.1 + u.2).val), Fin.ofNat 15 (9 + (u.1 - u.2).val)}
      let Q : Fin 4 × Fin 3 → Finset (Fin 15) := fun b =>
        {Fin.ofNat 15 (3*b.1.val), Fin.ofNat 15 (3*b.1.val + 1),
         Fin.ofNat 15 (3*b.1.val + 2), Fin.ofNat 15 (12 + (b.2 + 1).val),
         Fin.ofNat 15 (12 + (b.2 + 2).val)}
      (∀ p, p ∈ S ↔ (∃ u, p = (P u).image σ) ∨
        (∃ b, 0 < B b.1 b.2 ∧ p = (Q b).image σ)) ∧
      (∀ u, W ((P u).image σ) = 5) ∧
      (∀ b, W ((Q b).image σ) = B b.1 b.2) ∧
      (∀ p ∉ S, W p = 0)

/-- Proof: `Stars15.Grid.transport`. -/
def claim_grid_transport : Prop :=
  ∀ (A : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ),
    (∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) →
    (∀ p ∈ A, 0 ≤ w p) →
    (∀ x : Fin 15, (∑ p ∈ A.filter (fun p => x ∈ p), w p) ≤ 24) →
    (∑ p ∈ A, w p) = 81 →
    ∃ (σ : Equiv.Perm (Fin 15)) (B : Fin 4 → Fin 3 → ℝ),
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, (∑ j, B i j) = 9) ∧
      (∀ j, (∑ i, B i j) = 12) ∧
      A.filter (fun p => 0 < w p) =
        (Stars15.Grid.support B).image (fun p => p.image σ) ∧
      (∀ p : Finset (Fin 15),
        (if p.image σ ∈ A then w (p.image σ) else 0) = Stars15.Grid.weight B p)

end RefereeStatement
