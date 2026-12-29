import Paper041

/-!
# Problem 041 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper041.full_matrix`. -/
def claim_full_matrix : Prop :=
  ∀ {F : Type} {J : Type} [Finite F] {n : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table n
    F J}, 6 ≤ n → FreeBalance.Binary.Valid P A → ∃ D : FreeBalance.Binary.Table (n + (n - 1) / 3) F
    J, FreeBalance.Binary.Valid P D ∧ FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D
    ∧ FreeBalance.Binary.Balanced D

/-- Proof: `Paper041.two_each`. -/
def claim_two_each : Prop :=
  ∀ {I : Type} {n : ℕ} (A : Fin n → I → Bool) (i : I), (∃ j, i ≠ j ∧ ∀ a b, ∃ r, A r i = a ∧ A r j =
    b) → ∀ a : Bool, 2 ≤ (Finset.univ.filter fun r => A r i = a).card

/-- Proof: `Paper041.small_balanced`. -/
def claim_small_balanced : Prop :=
  ∀ {F : Type} {J : Type} {n : ℕ} (A : FreeBalance.Binary.Table n F J), n ≤ 5 → (∀ i : F, ∃ j : F ⊕
    J, Sum.inl i ≠ j ∧ ∀ a b, ∃ r, A r (.inl i) = a ∧ A r j = b) → FreeBalance.Binary.Balanced A

/-- Proof: `Paper041.encoded`. -/
def claim_encoded : Prop :=
  ∀ {V : Type} {E : Type} {n : ℕ} (P : E → Finset V) (A : Fin n → TestGraph.Row E),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition P) (FreeBalance.Binary.encode A) ↔
    TestGraph.Valid P A

/-- Proof: `Paper041.decoded`. -/
def claim_decoded : Prop :=
  ∀ {V : Type} {E : Type} {n : ℕ} (P : E → Finset V) (X : FreeBalance.Binary.Table n Unit E),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition P) X ↔ TestGraph.Valid P
    (FreeBalance.Binary.decode X)

/-- Proof: `Paper041.decoded_balance`. -/
def claim_decoded_balance : Prop :=
  ∀ {E : Type} {n : ℕ} (X : FreeBalance.Binary.Table n Unit E), FreeBalance.Binary.Balanced X ↔
    TestGraph.Balanced (FreeBalance.Binary.decode X)

/-- Proof: `FreeBalance.Binary.sharp_cost`. -/
def claim_sharp_cost : Prop :=
  ∀ N : ℕ, 6 ≤ N → (∃ A : FreeBalance.Binary.Table N Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) A ∧ ∃ D :
    FreeBalance.Binary.Table (N + (N - 1) / 3) Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) D ∧
    FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D)
    ∧ ∀ m, ∀ X : FreeBalance.Binary.Table m Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) X → N ≤ m ∧
    (FreeBalance.Binary.Balanced X → N + (N - 1) / 3 ≤ m)

/-- Proof: `Paper041.upgrade`. -/
def claim_upgrade : Prop :=
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] [Finite ι] {s : Finset α} {A : ι → Finset α} {C
    : γ → Finset α}, 6 ≤ s.card → FreeBalance.Covered s A C → ∃ d ⊆ s, d.card = (s.card - 1) / 3 ∧ ∃
    B : ι → Finset (α ⊕ α), FreeBalance.Covered (s.disjSum d) B (FreeBalance.repeatRows d C) ∧
    FreeBalance.Canonical (s.disjSum d) B

/-- Proof: `Paper041.level`. -/
def claim_level : Prop :=
  ∀ {α : Type} {ι : Type} (s : Finset α) (A : ι → Finset α) (k : ℕ), (∀ i, A i ⊆ s) → (∀ i j, A i ⊆
    A j → i = j) → (∀ i, (A i).card ≤ k) → (∀ i, (A i).card + k ≤ s.card) → ∃ B : ι → Finset α,
    Function.Injective B ∧ ∀ i, A i ⊆ B i ∧ B i ⊆ s ∧ (B i).card = k

/-- Proof: `Paper041.growth`. -/
def claim_growth : Prop :=
  ∀ {α : Type} {ι : Type} (Y : Finset α) (S : Finset ι) (x : ι → Finset α) (U : Finset (Finset α))
    (t : ℕ), (∀ i ∈ S, x i ⊆ Y ∧ (x i).card = t) → Set.InjOn x (S : Set ι) → (∀ y ∈ U, y.card = t +
    1) → (∀ i ∈ S, ∀ y : Finset α, y ⊆ Y → y.card = t + 1 → x i ⊆ y → y ∈ U) → S.card * (Y.card - t)
    ≤ U.card * (t + 1)

/-- Proof: `Paper041.next_level`. -/
def claim_next_level : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] (s : Finset α) (p : α), p ∈ s → ∀ t : ℕ, 3 * t
    + 2 ≤ s.card → 0 < t → ∀ A : ι → Finset α, Function.Injective A → (∀ i, A i ⊆ s ∧ (A i).card =
    t) → ∃ F : ι → Finset α, Function.Injective F ∧ ∀ i, F i ⊆ s.erase p ∧ (F i).card = t + 1 ∧ A i
    ⊆ insert p (F i)

/-- Proof: `Paper041.extend_small`. -/
def claim_extend_small : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] (s : Finset α) (p : α), p ∈ s → ∀ q t : ℕ, 3 *
    t + 2 ≤ s.card → 0 < t → t + 2 ≤ q → t + q < s.card → ∀ A : ι → Finset α, (∀ i, A i ⊆ s) → (∀ i
    j, A i ⊆ A j → i = j) → (∀ i, (A i).card ≤ t) → ∃ B : ι → Finset α, Function.Injective B ∧ ∀ i,
    B i ⊆ s ∧ (B i).card = q ∧ A i ⊆ B i ∧ p ∈ B i

/-- Proof: `Paper041.reserve`. -/
def claim_reserve : Prop :=
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] {s : Finset α} {A : ι → Finset α} {C : γ →
    Finset α}, FreeBalance.Covered s A C → ∀ r t : ℕ, r ≤ s.card → t ≤ r → ∃ d ⊆ s, d.card = r ∧ ∀ i
    X, FreeBalance.Side s (A i) X → X.card ≤ t → ∀ j, FreeBalance.Meet d (C j)

/-- Proof: `Paper041.orient`. -/
def claim_orient : Prop :=
  ∀ {α : Type} [DecidableEq α] {s X : Finset α}, X ⊆ s → ∀ {p : α}, p ∈ s → ∀ {q : ℕ}, s.card ≤ 2 *
    q → ∃ Y, FreeBalance.Side s X Y ∧ Y.card ≤ q ∧ (p ∉ Y → Y.card + q < s.card)

/-- Proof: `Paper041.fill`. -/
def claim_fill : Prop :=
  ∀ {α : Type} [DecidableEq α] {s d X : Finset α} {p : α}, p ∈ d → ∀ {q : ℕ}, s.card ≤ 2 * q →
    X.card ≤ q → (p ∉ X → X.card + q < s.card) → q ≤ X.card + d.card → ∃ T ⊆ d, (insert p X).card +
    T.card = q ∧ (p ∉ X → p ∉ T)

/-- Proof: `Paper041.four`. -/
def claim_four : Prop :=
  ∀ {α : Type} [DecidableEq α] {s X Y : Finset α} {p : α}, X ⊆ s → Y ⊆ s → p ∈ X → p ∈ Y → X.card =
    Y.card → X.card + Y.card ≤ s.card → X ≠ Y → ∀ U, FreeBalance.Side s X U → ∀ V, FreeBalance.Side
    s Y V → FreeBalance.Meet U V

/-- Proof: `Paper041.parts_distinct`. -/
def claim_parts_distinct : Prop :=
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] {s d : Finset α} {p : α} {q t : ℕ} {A X L R : ι
    → Finset α} {C : γ → Finset α}, FreeBalance.Parts s d p q t X L R → FreeBalance.Covered s A C →
    (∀ i, FreeBalance.Side s (A i) (X i)) → (∀ i, p ∉ X i → (X i).card + q < s.card) → (2 ≤ t →
    s.card < 2 * q) → Function.Injective (fun i => (L i).disjSum (R i))

/-- Proof: `Paper041.assemble`. -/
def claim_assemble : Prop :=
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] {s d : Finset α} {p : α}, d ⊆ s → p ∈ d → ∀ {q
    t : ℕ}, s.card ≤ 2 * q → t + 2 ≤ q → 3 * t + 2 ≤ s.card → 0 < t → t + q < s.card → q ≤ t + 1 +
    d.card → ∀ X : ι → Finset α, (∀ i, X i ⊆ s) → (∀ i j, X i ⊆ X j → i = j) → (∀ i, (X i).card ≤ q)
    → (∀ i, p ∉ X i → (X i).card + q < s.card) → ∃ L R, FreeBalance.Parts s d p q t X L R

/-- Proof: `Paper041.prepare`. -/
def claim_prepare : Prop :=
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J}, 0 <
    N → FreeBalance.Binary.Valid P A → FreeBalance.Covered Finset.univ (FreeBalance.Binary.supports
    A) (FreeBalance.Binary.classes A)

/-- Proof: `Paper041.standard_balanced`. -/
def claim_standard_balanced : Prop :=
  ∀ {F : Type} {J : Type} {N : ℕ} {A : FreeBalance.Binary.Table N F J}, FreeBalance.Binary.Standard
    A → FreeBalance.Binary.Balanced A

/-- Proof: `Paper041.legal_and_complete`. -/
def claim_legal_and_complete : Prop :=
  ∀ {F : Type} {J : Type} {N M : ℕ} {d : Finset (Fin N)} {B : F → Finset (Fin N ⊕ Fin N)} {A :
    FreeBalance.Binary.Table N F J} {P : (J → Bool) → Prop}, FreeBalance.Binary.Valid P A → ∀ e :
    Fin M ≃ ↥(FreeBalance.Binary.positions d), FreeBalance.Covered (FreeBalance.Binary.positions d)
    B (FreeBalance.repeatRows d (FreeBalance.Binary.classes A)) → FreeBalance.Binary.Valid P
    (FreeBalance.Binary.rewriteRows A B e)

/-- Proof: `Paper041.index_rows`. -/
def claim_index_rows : Prop :=
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J},
    FreeBalance.Binary.Valid P A → ∀ {d : Finset (Fin N)}, d.card = (N - 1) / 3 → ∀ {B : F → Finset
    (Fin N ⊕ Fin N)}, FreeBalance.Covered (FreeBalance.Binary.positions d) B (FreeBalance.repeatRows
    d (FreeBalance.Binary.classes A)) → FreeBalance.Canonical (FreeBalance.Binary.positions d) B → ∃
    D : FreeBalance.Binary.Table (N + (N - 1) / 3) F J, FreeBalance.Binary.Valid P D ∧
    FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D

/-- Proof: `Paper041.matrix`. -/
def claim_matrix : Prop :=
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J},
    FreeBalance.Binary.Law N F J → 6 ≤ N → FreeBalance.Binary.Valid P A → ∃ D :
    FreeBalance.Binary.Table (N + (N - 1) / 3) F J, FreeBalance.Binary.Valid P D ∧
    FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D

/-- Proof: `Paper041.apart`. -/
def claim_apart : Prop :=
  ∀ {V : Type} {E : Type} [Fintype V] {P : E → Finset V}, TestGraph.Good P → ∀ e : E, ∃ f, f ≠ e ∧
    Disjoint (P e) (P f)

/-- Proof: `Paper041.common_center`. -/
def claim_common_center : Prop :=
  ∀ {V : Type} {E : Type} [Fintype V] {P : E → Finset V}, TestGraph.Good P → ∀ {r : TestGraph.Row
    E}, TestGraph.Legal P r → ∃ x : V, ∀ e, r (some e) = true → x ∈ P e

/-- Proof: `Paper041.extendible_iff`. -/
def claim_extendible_iff : Prop :=
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ i j : Option E, i ≠ j
    → ∀ a b : Bool, TestGraph.Extendible P i j a b ↔ ¬ TestGraph.Forbidden P i j a b

/-- Proof: `Paper041.free_iff`. -/
def claim_free_iff : Prop :=
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ i, TestGraph.Free P i
    ↔ i = none

/-- Proof: `Paper041.reduced`. -/
def claim_reduced : Prop :=
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → TestGraph.Reduced P

/-- Proof: `Paper041.row_tags`. -/
def claim_row_tags : Prop :=
  ∀ {V : Type} {E : Type} {I : Type} {P : E → Finset V} {A : I → TestGraph.Row E} [Fintype V],
    TestGraph.Good P → TestGraph.Valid P A → ∃ z : I → V, Function.Surjective z ∧ ∀ e u, ∃ r, z r ∈
    P e ∧ A r none = u

/-- Proof: `Paper041.lower`. -/
def claim_lower : Prop :=
  ∀ {V : Type} {E : Type} {I : Type} {P : E → Finset V} {A : I → TestGraph.Row E} [DecidableEq V]
    [Fintype V] [Fintype I], TestGraph.Good P → TestGraph.Valid P A → ∃ (D : Finset V) (c : V →
    Bool), Fintype.card V + D.card ≤ Fintype.card I ∧ TestGraph.Proper P D c ∧ (TestGraph.Balanced A
    → TestGraph.EvenClasses D c)

/-- Proof: `Paper041.upper`. -/
def claim_upper : Prop :=
  ∀ {V : Type} {E : Type} [DecidableEq V] {P : E → Finset V} {D : Finset V} {c : V → Bool} [Fintype
    V], TestGraph.Good P → TestGraph.Proper P D c → TestGraph.Valid P (TestGraph.build P D c)

/-- Proof: `Paper041.build_injective`. -/
def claim_build_injective : Prop :=
  ∀ {V : Type} {E : Type} [DecidableEq V] {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ (D :
    Finset V) (c : V → Bool), Function.Injective (TestGraph.build P D c)

/-- Proof: `Paper041.build_size`. -/
def claim_build_size : Prop :=
  ∀ {V : Type} [Fintype V] (D : Finset V), Fintype.card (V ⊕ ↥D) = Fintype.card V + D.card

/-- Proof: `Paper041.build_balanced`. -/
def claim_build_balanced : Prop :=
  ∀ {V : Type} {E : Type} [DecidableEq V] [Fintype V] (P : E → Finset V) (D : Finset V) (c : V →
    Bool), TestGraph.Balanced (TestGraph.build P D c) ↔ TestGraph.EvenClasses D c

/-- Proof: `Paper041.ordinary_iff`. -/
def claim_ordinary_iff : Prop :=
  ∀ {V : Type} {E : Type} [Fintype V] [DecidableEq V] {P : E → Finset V}, TestGraph.Good P → ∀ b :
    ℕ, (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → TestGraph.Row E, TestGraph.Valid P A) ↔ ∃ D
    : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, TestGraph.Proper P D c

/-- Proof: `Paper041.balanced_iff`. -/
def claim_balanced_iff : Prop :=
  ∀ {V : Type} {E : Type} [Fintype V] [DecidableEq V] {P : E → Finset V}, TestGraph.Good P → ∀ b :
    ℕ, (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → TestGraph.Row E, TestGraph.Valid P A ∧
    TestGraph.Balanced A) ↔ ∃ D : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, TestGraph.Proper P D c ∧
    TestGraph.EvenClasses D c

/-- Proof: `TestGraph.Bip.good`. -/
def claim_good : Prop :=
  ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → 5 ≤ a + b → TestGraph.Good (TestGraph.Bip.ends a b)

/-- Proof: `TestGraph.Bip.deletion_lower`. -/
def claim_deletion_lower : Prop :=
  ∀ {a b : ℕ} {D : Finset (TestGraph.Bip.Vertex a b)} {c : TestGraph.Bip.Vertex a b → Bool},
    TestGraph.Proper (TestGraph.Bip.ends a b) D c → TestGraph.EvenClasses D c → min a (b - a - 1) ≤
    D.card

/-- Proof: `TestGraph.Bip.deletion_upper`. -/
def claim_deletion_upper : Prop :=
  ∀ {a b : ℕ}, a ≤ b → ∃ D : Finset (TestGraph.Bip.Vertex a b), D.card = min a (b - a - 1) ∧ ∃ c,
    TestGraph.Proper (TestGraph.Bip.ends a b) D c ∧ TestGraph.EvenClasses D c

/-- Proof: `TestGraph.Bip.minima`. -/
def claim_minima : Prop :=
  ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → 5 ≤ a + b → TestGraph.Bip.Ordinary (TestGraph.Bip.ends a b) (a + b) ∧
    TestGraph.Bip.BalancedMin (TestGraph.Bip.ends a b) (a + b + min a (b - a - 1))

/-- Proof: `TestGraph.Bip.sizes`. -/
def claim_sizes : Prop :=
  ∀ N : ℕ, 6 ≤ N → 2 ≤ TestGraph.Bip.small N ∧ TestGraph.Bip.small N ≤ TestGraph.Bip.large N ∧
    TestGraph.Bip.small N + TestGraph.Bip.large N = N ∧ min (TestGraph.Bip.small N)
    (TestGraph.Bip.large N - TestGraph.Bip.small N - 1) = (N - 1) / 3

/-- Proof: `TestGraph.Bip.sharp`. -/
def claim_sharp : Prop :=
  ∀ N : ℕ, 6 ≤ N → TestGraph.Good (TestGraph.Bip.family N) ∧ TestGraph.Reduced (TestGraph.Bip.family
    N) ∧ (∀ i, TestGraph.Free (TestGraph.Bip.family N) i ↔ i = none) ∧ TestGraph.Bip.Ordinary
    (TestGraph.Bip.family N) N ∧ TestGraph.Bip.BalancedMin (TestGraph.Bip.family N) (N + (N - 1) /
    3)

/-- Proof: `TestGraph.Bip.six`. -/
def claim_six : Prop :=
  TestGraph.Good (TestGraph.Bip.ends 2 4) ∧ TestGraph.Reduced (TestGraph.Bip.ends 2 4) ∧ (∀ i,
    TestGraph.Free (TestGraph.Bip.ends 2 4) i ↔ i = none) ∧ TestGraph.Bip.Ordinary
    (TestGraph.Bip.ends 2 4) 6 ∧ TestGraph.Bip.BalancedMin (TestGraph.Bip.ends 2 4) 7

/-- Proof: `TestGraph.Bip.six_gap`. -/
def claim_six_gap : Prop :=
  (∃ A : Fin 6 → TestGraph.Row (Fin 2 × Fin 4), TestGraph.Valid (TestGraph.Bip.ends 2 4) A) ∧ (∀ A :
    Fin 6 → TestGraph.Row (Fin 2 × Fin 4), TestGraph.Valid (TestGraph.Bip.ends 2 4) A → ¬
    TestGraph.Balanced A) ∧ (∃ A : Fin 7 → TestGraph.Row (Fin 2 × Fin 4), TestGraph.Valid
    (TestGraph.Bip.ends 2 4) A ∧ TestGraph.Balanced A)

end RefereeStatement
