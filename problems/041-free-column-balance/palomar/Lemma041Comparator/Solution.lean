module

public import Lemma041.Paper041

@[expose] public section

theorem Lemma041Comparator.full_matrix :
  ∀ {F : Type} {J : Type} [Finite F] {n : ℕ} {P : (J → Bool) → Prop} {A : FreeBalance.Binary.Table n
    F J}, 6 ≤ n → FreeBalance.Binary.Valid P A → ∃ D : FreeBalance.Binary.Table (n + (n - 1) / 3) F
    J, FreeBalance.Binary.Valid P D ∧ FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D
    ∧ FreeBalance.Binary.Balanced D :=
  @Paper041.full_matrix

theorem Lemma041Comparator.sharp_cost :
  ∀ N : ℕ, 6 ≤ N → (∃ A : FreeBalance.Binary.Table N Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) A ∧ ∃ D :
    FreeBalance.Binary.Table (N + (N - 1) / 3) Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) D ∧
    FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D)
    ∧ ∀ m, ∀ X : FreeBalance.Binary.Table m Unit (FreeBalance.Binary.Labels N),
    FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) X → N ≤ m ∧
    (FreeBalance.Binary.Balanced X → N + (N - 1) / 3 ≤ m) :=
  @FreeBalance.Binary.sharp_cost
