import Paper053

/-!
# Problem 053 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper053.total_six`. -/
def claim_total_six : Prop :=
  ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj], (∀ i ∈ V, 6 ≤ (V.filter
    (G.Adj i)).card) → ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 11466 * S.card ≤ 3821 * V.card

/-- Proof: `Paper053.six`. -/
def claim_six : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι] (V : Finset α) (E : Finset ι) (F : ι →
    Finset α), (∀ i ∈ E, 6 ≤ (V.filter fun x => x ∈ F i).card) → ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F
    i) ∧ 11466 * S.card ≤ 2292 * V.card + 1529 * E.card

/-- Proof: `Paper053.transversal`. -/
def claim_transversal : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι] (V : Finset α) (E : Finset ι) (F : ι →
    Finset α) {d : ℕ}, 4 ≤ d → (∀ i ∈ E, d + 1 ≤ (V.filter fun x => x ∈ F i).card) → ∃ S ⊆ V, (∀ i ∈
    E, ∃ x ∈ S, x ∈ F i) ∧ ((d : ℝ) + 1) * S.card ≤ Reflected.vertex d * V.card + Reflected.edge d *
    E.card

/-- Proof: `Paper053.total_bound`. -/
def claim_total_bound : Prop :=
  ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj] {d : ℕ}, 4 ≤ d → (∀ i ∈ V, d
    + 1 ≤ (V.filter (G.Adj i)).card) → ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ ((d : ℝ) + 1) *
    S.card ≤ (Reflected.vertex d + Reflected.edge d) * V.card

/-- Proof: `Paper053.total_five`. -/
def claim_total_five : Prop :=
  ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj], (∀ i ∈ V, 5 ≤ (V.filter
    (G.Adj i)).card) → ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 51 * S.card ≤ 19 * V.card

/-- Proof: `Paper053.five`. -/
def claim_five : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι] (V : Finset α) (E : Finset ι) (F : ι →
    Finset α), (∀ i ∈ E, 5 ≤ (V.filter fun x => x ∈ F i).card) → ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F
    i) ∧ 51 * S.card ≤ 11 * V.card + 8 * E.card

/-- Proof: `Paper053.cover_bound`. -/
def claim_cover_bound : Prop :=
  ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α) {d k t : ℕ}, 4 ≤ d → t +
    1 ≤ V.card → k + (d + 1) ≤ V.card → (∀ i ∈ I, (B i).card ≤ k) → (∀ T ⊆ V, T.card = t → ∃ i ∈ I,
    T ⊆ B i) → ((d : ℝ) + 1) * ((t : ℝ) + 1) ≤ Reflected.vertex d * V.card + Reflected.edge d *
    I.card

/-- Proof: `Paper053.cover_six`. -/
def claim_cover_six : Prop :=
  ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α) {k t : ℕ}, t + 1 ≤ V.card
    → k + 6 ≤ V.card → (∀ i ∈ I, (B i).card ≤ k) → (∀ T ⊆ V, T.card = t → ∃ i ∈ I, T ⊆ B i) → 11466
    * (t + 1) ≤ 2292 * V.card + 1529 * I.card

/-- Proof: `Paper053.cover60`. -/
def claim_cover60 : Prop :=
  ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α), V.card = 60 → (∀ i ∈ I,
    (B i).card ≤ 54) → (∀ T ⊆ V, T.card = 19 → ∃ i ∈ I, T ⊆ B i) → 61 ≤ I.card

/-- Proof: `Reflected.fifteen`. -/
def claim_fifteen : Prop :=
  (∀ x : Fin 15, Reflected.near x x = false) ∧ (∀ x y : Fin 15, Reflected.near x y = Reflected.near
    y x) ∧ (∀ x : Fin 15, (Finset.univ.filter fun y => Reflected.near x y = true).card = 6) ∧ (∀ x :
    Fin 15, Reflected.near 0 x = true → Reflected.near 7 x = false) ∧ (Reflected.near 0 1 &&
    Reflected.near 3 1 && Reflected.near 3 4 && Reflected.near 7 4) ∧ (∀ x : Fin 15, Reflected.near
    x 0 || Reflected.near x 3 || Reflected.near x 7 || Reflected.near x 10) ∧ (∀ a b c : Fin 15, ∃ x
    : Fin 15, Reflected.near x a = false ∧ Reflected.near x b = false ∧ Reflected.near x c = false)
    ∧ (∀ s : ℕ, 11466 * s ≤ 3821 * 15 → s ≤ 4)

/-- Proof: `Reflected.threshold`. -/
def claim_threshold : Prop :=
  (∀ x : Fin 6, (Finset.univ.erase x).card = 5) ∧ (∀ S : Finset (Fin 6), (∀ x : Fin 6, ∃ y ∈ S, x ≠
    y) → 3821 * 6 < 11466 * S.card)

/-- Proof: `Reflected.crosses`. -/
def claim_crosses : Prop :=
  Reflected.vertex 5 + Reflected.edge 5 < 2 ∧ ∀ r : ℕ, 4 ≤ r → 2 < CriticalJoin.Lines.a r + 6 *
    CriticalJoin.Lines.b r

/-- Proof: `Reflected.balanced`. -/
def claim_balanced : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ {r : ℕ}, 4 ≤ r → Reflected.vertex d + Reflected.edge d < CriticalJoin.Lines.a
    r + ((d : ℝ) + 1) * CriticalJoin.Lines.b r

/-- Proof: `Reflected.best`. -/
def claim_best : Prop :=
  ∀ {h r : ℕ}, 4 ≤ h → 4 ≤ r → CriticalJoin.Lines.a h + (h : ℝ) * CriticalJoin.Lines.b h ≤
    CriticalJoin.Lines.a r + (h : ℝ) * CriticalJoin.Lines.b r

/-- Proof: `Reflected.improve`. -/
def claim_improve : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ∀ {n m : ℝ}, m < ((d : ℝ) + 1) * n → Reflected.vertex d * n + Reflected.edge d
    * m < CriticalJoin.Lines.a (d + 1) * n + ((d : ℝ) + 1) * CriticalJoin.Lines.b (d + 1) * m

/-- Proof: `Reflected.gap`. -/
def claim_gap : Prop :=
  ∀ {d : ℕ} (n m : ℝ), CriticalJoin.Lines.a (d + 1) * n + ((d : ℝ) + 1) * CriticalJoin.Lines.b (d +
    1) * m - (Reflected.vertex d * n + Reflected.edge d * m) = (Reflected.edge d - ((d : ℝ) + 1) *
    CriticalJoin.Lines.b (d + 1)) * (((d : ℝ) + 1) * n - m)

/-- Proof: `Reflected.small`. -/
def claim_small : Prop :=
  Reflected.vertex 4 = 55 / 51 ∧ Reflected.edge 4 = 40 / 51 ∧ Reflected.vertex 5 = 2292 / 1911 ∧
    Reflected.edge 5 = 1529 / 1911

/-- Proof: `Reflected.normalized`. -/
def claim_normalized : Prop :=
  ∀ d : ℕ, Reflected.vertex d + ((d : ℝ) + 1) * Reflected.edge d = (d : ℝ) + 1

/-- Proof: `Reflected.gain_pos`. -/
def claim_gain_pos : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → 0 < Reflected.gain d

/-- Proof: `Reflected.vertex_pos`. -/
def claim_vertex_pos : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → 0 < Reflected.vertex d

/-- Proof: `Reflected.edge_pos`. -/
def claim_edge_pos : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → 0 < Reflected.edge d

/-- Proof: `Reflected.step`. -/
def claim_step : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ((d : ℝ)^2 + 1) * (Reflected.edge d - ((d : ℝ) + 1) * CriticalJoin.Lines.b (d +
    1)) = CriticalJoin.Lines.D (d + 1)

/-- Proof: `Reflected.drop`. -/
def claim_drop : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → 0 < Reflected.edge d - ((d : ℝ) + 1) * CriticalJoin.Lines.b (d + 1)

/-- Proof: `Reflected.pays`. -/
def claim_pays : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → ((d : ℝ)^2 + 1) * Reflected.gain d ≤ 2 * CriticalJoin.Lines.a d + ((d : ℝ) + 1)
    * CriticalJoin.Lines.b d * d - ((d : ℝ) + 1)

/-- Proof: `Paper053.indexed`. -/
def claim_indexed : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D] (A : Finset D) (G : D → Finset X) (U :
    Finset X) {d : ℕ}, 4 ≤ d → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) → ∃ S ⊆ A, (∀ p ∈
    U, ∃ i ∈ S, p ∈ G i) ∧ ((d : ℝ) + 1) * S.card ≤ Reflected.vertex d * A.card + Reflected.edge d *
    U.card

/-- Proof: `Paper053.capped`. -/
def claim_capped : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D] (A : Finset D) (G : D → Finset X) (U :
    Finset X) {d : ℕ}, 4 ≤ d → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) → (∀ i ∈ A, (G i
    ∩ U).card ≤ d) → ((d : ℝ) + 1) * ((A.image G).coveringNum U : ℝ) ≤ Reflected.vertex d * A.card +
    Reflected.edge d * U.card

/-- Proof: `Paper053.incidence`. -/
def claim_incidence : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] {A : Finset D} {G : D → Finset X} {U : Finset X} {d : ℕ},
    4 ≤ d → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) → (∀ i ∈ A, (G i ∩ U).card ≤ d) → (d
    + 1) * U.card ≤ (d - 1) * A.card + (A.filter fun i => (G i ∩ U).card = d).card

/-- Proof: `Paper053.residual`. -/
def claim_residual : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] {A H : Finset D} {G : D → Finset X} {U : Finset X} {x : D
    → ℝ} {d : ℕ}, 4 ≤ d → (∀ i ∈ A, 0 ≤ x i) → (∀ p ∈ U, (∑ i ∈ A, if p ∈ G i then x i else 0) = 1)
    → ((d : ℝ) + 1) * (∑ i ∈ A, x i) = (A.card : ℝ) → H ⊆ A → (∀ i ∈ H, (G i ∩ U).card = d ∧ ((d :
    ℝ) + 1) * x i = 2) → ∃ T ⊆ H, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i ∩ U) (G j ∩ U)) ∧ 2 *
    H.card + d * T.card ≤ (d * d + 2) * T.card ∧ ((d : ℝ) + 1) * ((A.image G).coveringNum U : ℝ) +
    (2 * CriticalJoin.Lines.a d + ((d : ℝ) + 1) * CriticalJoin.Lines.b d * d - ((d : ℝ) + 1)) *
    T.card ≤ CriticalJoin.Lines.a d * A.card + ((d : ℝ) + 1) * CriticalJoin.Lines.b d * U.card

/-- Proof: `Paper053.weigh`. -/
def claim_weigh : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D] (A : Finset D) (G : D → Finset X) (U :
    Finset X) {d h : ℕ}, 0 < d → 0 < h → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = h) → ∃ x : D →
    ℝ, (∀ i ∈ A, 0 ≤ x i) ∧ (∀ p ∈ U, (∑ i ∈ A, if p ∈ G i then x i else 0) = 1) ∧ (∑ i ∈ A, x i) =
    (A.card : ℝ) / h ∧ (A.filter fun i => (G i ∩ U).card = d).card ≤ U.card + 2 * (A.filter fun i =>
    (G i ∩ U).card = d ∧ x i = 2 / (h : ℝ)).card

end RefereeStatement
