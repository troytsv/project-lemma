module

public import Lemma041.FBSharp

@[expose] public section

/-!
For the shared statement reader, specialize only the universe levels.
The file checks/joint/Levels.lean.in compares the original theorem types,
including their independent universes. All proofs here are direct applications.
-/
namespace Paper041

theorem full_matrix :
  ∀ {F : Type} {J : Type} [Finite F] {n : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table
    n F J}, 6 ≤ n → FreeBalance.Binary.Valid P A → ∃ D : FreeBalance.Binary.Table (n + (n - 1) / 3)
    F J, FreeBalance.Binary.Valid P D ∧ FreeBalance.Binary.Retains A D ∧
    FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D :=
  @FreeBalance.Binary.full_matrix.{0, 0}

theorem two_each :
  ∀ {I : Type} {n : ℕ} (A : Fin n → I → Bool) (i : I), (∃ j, i ≠ j ∧ ∀ a b, ∃ r, A r i = a ∧ A r j
    = b) → ∀ a : Bool, 2 ≤ (Finset.univ.filter fun r => A r i = a).card :=
  @FreeBalance.Binary.two_each.{0}

theorem small_balanced :
  ∀ {F : Type} {J : Type} {n : ℕ} (A : FreeBalance.Binary.Table n F J), n ≤ 5 → (∀ i : F, ∃ j : F ⊕
    J, Sum.inl i ≠ j ∧ ∀ a b, ∃ r, A r (.inl i) = a ∧ A r j = b) → FreeBalance.Binary.Balanced A :=
  @FreeBalance.Binary.small_balanced.{0, 0}

theorem encoded :
  ∀ {V : Type} {E : Type} {n : ℕ} (P : E → Finset V) (A : Fin n → TestGraph.Row E),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition P) (FreeBalance.Binary.encode A) ↔
    TestGraph.Valid P A :=
  @FreeBalance.Binary.encoded.{0, 0}

theorem decoded :
  ∀ {V : Type} {E : Type} {n : ℕ} (P : E → Finset V) (X : FreeBalance.Binary.Table n Unit E),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition P) X ↔ TestGraph.Valid P
    (FreeBalance.Binary.decode X) :=
  @FreeBalance.Binary.decoded.{0, 0}

theorem decoded_balance :
  ∀ {E : Type} {n : ℕ} (X : FreeBalance.Binary.Table n Unit E), FreeBalance.Binary.Balanced X ↔
    TestGraph.Balanced (FreeBalance.Binary.decode X) :=
  @FreeBalance.Binary.decoded_balance.{0}

theorem upgrade :
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] [Finite ι] {s : Finset α} {A : ι → Finset α}
    {C : γ → Finset α}, 6 ≤ s.card → FreeBalance.Covered s A C → ∃ d ⊆ s, d.card = (s.card - 1) / 3
    ∧ ∃ B : ι → Finset (α ⊕ α), FreeBalance.Covered (s.disjSum d) B (FreeBalance.repeatRows d C) ∧
    FreeBalance.Canonical (s.disjSum d) B :=
  @FreeBalance.upgrade.{0, 0, 0}

theorem level :
  ∀ {α : Type} {ι : Type} (s : Finset α) (A : ι → Finset α) (k : ℕ), (∀ i, A i ⊆ s) → (∀ i j, A i ⊆
    A j → i = j) → (∀ i, (A i).card ≤ k) → (∀ i, (A i).card + k ≤ s.card) → ∃ B : ι → Finset α,
    Function.Injective B ∧ ∀ i, A i ⊆ B i ∧ B i ⊆ s ∧ (B i).card = k :=
  @FreeBalance.level.{0, 0}

theorem growth :
  ∀ {α : Type} {ι : Type} (Y : Finset α) (S : Finset ι) (x : ι → Finset α) (U : Finset (Finset α))
    (t : ℕ), (∀ i ∈ S, x i ⊆ Y ∧ (x i).card = t) → Set.InjOn x (S : Set ι) → (∀ y ∈ U, y.card = t +
    1) → (∀ i ∈ S, ∀ y : Finset α, y ⊆ Y → y.card = t + 1 → x i ⊆ y → y ∈ U) → S.card * (Y.card -
    t) ≤ U.card * (t + 1) :=
  @FreeBalance.growth.{0, 0}

theorem next_level :
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] (s : Finset α) (p : α), p ∈ s → ∀ t : ℕ, 3 * t
    + 2 ≤ s.card → 0 < t → ∀ A : ι → Finset α, Function.Injective A → (∀ i, A i ⊆ s ∧ (A i).card =
    t) → ∃ F : ι → Finset α, Function.Injective F ∧ ∀ i, F i ⊆ s.erase p ∧ (F i).card = t + 1 ∧ A i
    ⊆ insert p (F i) :=
  @FreeBalance.nextLevel.{0, 0}

theorem extend_small :
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] (s : Finset α) (p : α), p ∈ s → ∀ q t : ℕ, 3 *
    t + 2 ≤ s.card → 0 < t → t + 2 ≤ q → t + q < s.card → ∀ A : ι → Finset α, (∀ i, A i ⊆ s) → (∀ i
    j, A i ⊆ A j → i = j) → (∀ i, (A i).card ≤ t) → ∃ B : ι → Finset α, Function.Injective B ∧ ∀ i,
    B i ⊆ s ∧ (B i).card = q ∧ A i ⊆ B i ∧ p ∈ B i :=
  @FreeBalance.extendSmall.{0, 0}

theorem reserve :
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] {s : Finset α} {A : ι → Finset α} {C : γ →
    Finset α}, FreeBalance.Covered s A C → ∀ r t : ℕ, r ≤ s.card → t ≤ r → ∃ d ⊆ s, d.card = r ∧ ∀
    i X, FreeBalance.Side s (A i) X → X.card ≤ t → ∀ j, FreeBalance.Meet d (C j) :=
  @FreeBalance.reserve.{0, 0, 0}

theorem orient :
  ∀ {α : Type} [DecidableEq α] {s X : Finset α}, X ⊆ s → ∀ {p : α}, p ∈ s → ∀ {q : ℕ}, s.card ≤ 2 *
    q → ∃ Y, FreeBalance.Side s X Y ∧ Y.card ≤ q ∧ (p ∉ Y → Y.card + q < s.card) :=
  @FreeBalance.orient.{0}

theorem fill :
  ∀ {α : Type} [DecidableEq α] {s d X : Finset α} {p : α}, p ∈ d → ∀ {q : ℕ}, s.card ≤ 2 * q →
    X.card ≤ q → (p ∉ X → X.card + q < s.card) → q ≤ X.card + d.card → ∃ T ⊆ d, (insert p X).card +
    T.card = q ∧ (p ∉ X → p ∉ T) :=
  @FreeBalance.fill.{0}

theorem four :
  ∀ {α : Type} [DecidableEq α] {s X Y : Finset α} {p : α}, X ⊆ s → Y ⊆ s → p ∈ X → p ∈ Y → X.card =
    Y.card → X.card + Y.card ≤ s.card → X ≠ Y → ∀ U, FreeBalance.Side s X U → ∀ V, FreeBalance.Side
    s Y V → FreeBalance.Meet U V :=
  @FreeBalance.four.{0}

theorem parts_distinct :
  ∀ {α : Type} {ι : Type} {γ : Type} [DecidableEq α] {s d : Finset α} {p : α} {q t : ℕ} {A X L R :
    ι → Finset α} {C : γ → Finset α}, FreeBalance.Parts s d p q t X L R → FreeBalance.Covered s A C
    → (∀ i, FreeBalance.Side s (A i) (X i)) → (∀ i, p ∉ X i → (X i).card + q < s.card) → (2 ≤ t →
    s.card < 2 * q) → Function.Injective (fun i => (L i).disjSum (R i)) :=
  @FreeBalance.Parts.distinct.{0, 0, 0}

theorem assemble :
  ∀ {α : Type} {ι : Type} [DecidableEq α] [Finite ι] {s d : Finset α} {p : α}, d ⊆ s → p ∈ d → ∀ {q
    t : ℕ}, s.card ≤ 2 * q → t + 2 ≤ q → 3 * t + 2 ≤ s.card → 0 < t → t + q < s.card → q ≤ t + 1 +
    d.card → ∀ X : ι → Finset α, (∀ i, X i ⊆ s) → (∀ i j, X i ⊆ X j → i = j) → (∀ i, (X i).card ≤
    q) → (∀ i, p ∉ X i → (X i).card + q < s.card) → ∃ L R, FreeBalance.Parts s d p q t X L R :=
  @FreeBalance.assemble.{0, 0}

theorem prepare :
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J}, 0 <
    N → FreeBalance.Binary.Valid P A → FreeBalance.Covered Finset.univ (FreeBalance.Binary.supports
    A) (FreeBalance.Binary.classes A) :=
  @FreeBalance.Binary.prepare.{0, 0}

theorem standard_balanced :
  ∀ {F : Type} {J : Type} {N : ℕ} {A : FreeBalance.Binary.Table N F J}, FreeBalance.Binary.Standard
    A → FreeBalance.Binary.Balanced A :=
  @FreeBalance.Binary.standard_balanced.{0, 0}

theorem legal_and_complete :
  ∀ {F : Type} {J : Type} {N M : ℕ} {d : Finset (Fin N)} {B : F → Finset (Fin N ⊕ Fin N)} {A :
    FreeBalance.Binary.Table N F J} {P : (J → Bool) → Prop}, FreeBalance.Binary.Valid P A → ∀ e :
    Fin M ≃ ↥(FreeBalance.Binary.positions d), FreeBalance.Covered (FreeBalance.Binary.positions d)
    B (FreeBalance.repeatRows d (FreeBalance.Binary.classes A)) → FreeBalance.Binary.Valid P
    (FreeBalance.Binary.rewriteRows A B e) :=
  @FreeBalance.Binary.legal_and_complete.{0, 0}

theorem index_rows :
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J},
    FreeBalance.Binary.Valid P A → ∀ {d : Finset (Fin N)}, d.card = (N - 1) / 3 → ∀ {B : F → Finset
    (Fin N ⊕ Fin N)}, FreeBalance.Covered (FreeBalance.Binary.positions d) B
    (FreeBalance.repeatRows d (FreeBalance.Binary.classes A)) → FreeBalance.Canonical
    (FreeBalance.Binary.positions d) B → ∃ D : FreeBalance.Binary.Table (N + (N - 1) / 3) F J,
    FreeBalance.Binary.Valid P D ∧ FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D :=
  @FreeBalance.Binary.index_rows.{0, 0}

theorem matrix :
  ∀ {F : Type} {J : Type} {N : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table N F J},
    FreeBalance.Binary.Law N F J → 6 ≤ N → FreeBalance.Binary.Valid P A → ∃ D :
    FreeBalance.Binary.Table (N + (N - 1) / 3) F J, FreeBalance.Binary.Valid P D ∧
    FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D :=
  @FreeBalance.Binary.matrix.{0, 0}

theorem apart :
  ∀ {V : Type} {E : Type} [Fintype V] {P : E → Finset V}, TestGraph.Good P → ∀ e : E, ∃ f, f ≠ e ∧
    Disjoint (P e) (P f) :=
  @TestGraph.apart.{0, 0}

theorem common_center :
  ∀ {V : Type} {E : Type} [Fintype V] {P : E → Finset V}, TestGraph.Good P → ∀ {r : TestGraph.Row
    E}, TestGraph.Legal P r → ∃ x : V, ∀ e, r (some e) = true → x ∈ P e :=
  @TestGraph.common_center.{0, 0}

theorem extendible_iff :
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ i j : Option E, i ≠
    j → ∀ a b : Bool, TestGraph.Extendible P i j a b ↔ ¬ TestGraph.Forbidden P i j a b :=
  @TestGraph.extendible_iff.{0, 0}

theorem free_iff :
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ i, TestGraph.Free P
    i ↔ i = none :=
  @TestGraph.free_iff.{0, 0}

theorem reduced :
  ∀ {V : Type} {E : Type} {P : E → Finset V} [Fintype V], TestGraph.Good P → TestGraph.Reduced P :=
  @TestGraph.reduced.{0, 0}

theorem row_tags :
  ∀ {V : Type} {E : Type} {I : Type} {P : E → Finset V} {A : I → TestGraph.Row E} [Fintype V],
    TestGraph.Good P → TestGraph.Valid P A → ∃ z : I → V, Function.Surjective z ∧ ∀ e u, ∃ r, z r ∈
    P e ∧ A r none = u :=
  @TestGraph.row_tags.{0, 0, 0}

theorem lower :
  ∀ {V : Type} {E : Type} {I : Type} {P : E → Finset V} {A : I → TestGraph.Row E} [DecidableEq V]
    [Fintype V] [Fintype I], TestGraph.Good P → TestGraph.Valid P A → ∃ (D : Finset V) (c : V →
    Bool), Fintype.card V + D.card ≤ Fintype.card I ∧ TestGraph.Proper P D c ∧ (TestGraph.Balanced
    A → TestGraph.EvenClasses D c) :=
  @TestGraph.lower.{0, 0, 0}

theorem upper :
  ∀ {V : Type} {E : Type} [DecidableEq V] {P : E → Finset V} {D : Finset V} {c : V → Bool} [Fintype
    V], TestGraph.Good P → TestGraph.Proper P D c → TestGraph.Valid P (TestGraph.build P D c) :=
  @TestGraph.upper.{0, 0}

theorem build_injective :
  ∀ {V : Type} {E : Type} [DecidableEq V] {P : E → Finset V} [Fintype V], TestGraph.Good P → ∀ (D :
    Finset V) (c : V → Bool), Function.Injective (TestGraph.build P D c) :=
  @TestGraph.build_injective.{0, 0}

theorem build_size :
  ∀ {V : Type} [Fintype V] (D : Finset V), Fintype.card (V ⊕ ↥D) = Fintype.card V + D.card :=
  @TestGraph.build_size.{0}

theorem build_balanced :
  ∀ {V : Type} {E : Type} [DecidableEq V] [Fintype V] (P : E → Finset V) (D : Finset V) (c : V →
    Bool), TestGraph.Balanced (TestGraph.build P D c) ↔ TestGraph.EvenClasses D c :=
  @TestGraph.build_balanced.{0, 0}

theorem ordinary_iff :
  ∀ {V : Type} {E : Type} [Fintype V] [DecidableEq V] {P : E → Finset V}, TestGraph.Good P → ∀ b :
    ℕ, (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → TestGraph.Row E, TestGraph.Valid P A) ↔ ∃ D
    : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, TestGraph.Proper P D c :=
  @TestGraph.ordinary_iff.{0, 0}

theorem balanced_iff :
  ∀ {V : Type} {E : Type} [Fintype V] [DecidableEq V] {P : E → Finset V}, TestGraph.Good P → ∀ b :
    ℕ, (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → TestGraph.Row E, TestGraph.Valid P A ∧
    TestGraph.Balanced A) ↔ ∃ D : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, TestGraph.Proper P D c ∧
    TestGraph.EvenClasses D c :=
  @TestGraph.balanced_iff.{0, 0}

end Paper041
