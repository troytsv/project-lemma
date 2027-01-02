import Paper054

/-!
# Problem 054 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `BinaryCover.dyadic`. -/
def claim_dyadic : Prop :=
  ∀ {m g a : ℕ}, 3 ≤ g → g + 3 ≤ m → 2 ^ a ∣ g →
    ∃ E : ℕ, BinaryCover.Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E ∧
      g * E < 4 * (2 ^ (g - 1) - 2 ^ a) * (m + g - 1) ^ 3 ∧
      BinaryCover.Bound (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E)

/-- Proof: `BinaryCover.baseline`. -/
def claim_baseline : Prop :=
  ∀ {b m g : ℕ}, 3 ≤ g → 1 ≤ m →
    BinaryCover.Bound (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) b → 2 ^ (m + g) ≤ b

/-- Proof: `BinaryCover.System.shared`. -/
def claim_edits : Prop :=
  ∀ {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N]
      {k t : ℕ} {F : Finset (Finset P)} (L : BinaryCover.System P N) {r : ℕ},
    Fintype.card P = 2 * k → Fintype.card N = 2 ^ t →
    8 * k ≤ 3 * 2 ^ t → t ≤ k → 0 < r → 64 * r ≤ t →
    BinaryCover.Covering F k t → (L.edits F).card ≤ 2 ^ r →
    2 * k * (2 ^ (t + 1) - 2) + 324 * (2 ^ t - 2 * k) * r ^ 3 ≤ 2 * k * F.card

/-- Proof: `BinaryCover.System.dyadicShared`. -/
def claim_shared : Prop :=
  ∀ {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N]
      {F : Finset (Finset P)} (L : BinaryCover.System P N) {m g r : ℕ},
    3 ≤ g → 1 ≤ m → 0 < r → 64 * r ≤ m + g - 1 →
    Fintype.card P = g * 2 ^ m → Fintype.card N = 2 ^ (m + g - 1) →
    BinaryCover.Covering F (g * 2 ^ (m - 1)) (m + g - 1) →
    (L.edits F).card ≤ 2 ^ r → g * (2 ^ (m + g) - 2) + 324 * (2 ^ (g - 1) - g) * r ^ 3 ≤ g * F.card

/-- Proof: `BinaryCover.Nearby.lower`. -/
def claim_near_lower : Prop :=
  ∀ {m g r b : ℕ}, 3 ≤ g → 1 ≤ m → 0 < r → 64 * r ≤ m + g - 1 →
    BinaryCover.Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) b (2 ^ r) →
    g * (2 ^ (m + g) - 2) + 324 * (2 ^ (g - 1) - g) * r ^ 3 ≤ g * b

/-- Proof: `BinaryCover.construction`. -/
def claim_near_upper : Prop :=
  ∀ {m g a r : ℕ}, 3 ≤ g → 2 ^ a ∣ g → g + 40 ≤ r → 2 * g ≤ r →
    64 * r ≤ m + g - 1 → m + g - 1 < 64 * (r + 1) →
    ∃ E : ℕ, g * E < 4 * (2 ^ (g - 1) - 2 ^ a) * (m + g - 1) ^ 3 ∧
      BinaryCover.Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E) (2 ^ r)

/-- Proof: `BinaryCover.Budget.lower`. -/
def claim_separate : Prop :=
  ∀ {E m g : ℕ}, 3 ≤ g → 1 ≤ m →
    BinaryCover.Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E →
    2 ^ (g - 1) * BinaryCover.cubic (m + g - 1) ≤ g * (BinaryCover.cubic (m + g - 1) + E)

/-- Proof: `BinaryCover.Budget.realize`. -/
def claim_realize : Prop :=
  ∀ {k t E : ℕ}, BinaryCover.Budget (2 * k) k t E → 0 < t → t ≤ k →
    BinaryCover.Nearby (2 * k) k t (2 ^ (t + 1) - 2 + E) (3 * E)

/-- Proof: `BinaryCover.Budget.near`. -/
def claim_realize_dyadic : Prop :=
  ∀ {m g E : ℕ}, 3 ≤ g → 1 ≤ m → BinaryCover.Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E →
    BinaryCover.Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E) (3 * E)

/-- Proof: `BinaryCover.Nearby.bound`. -/
def claim_ordinary : Prop :=
  ∀ {k v t b D : ℕ}, BinaryCover.Nearby v k t b D → BinaryCover.Bound v k t b

/-- Proof: `BinaryCover.exampleUpper`. -/
def claim_example_upper : Prop :=
  BinaryCover.Bound 4096 2048 13 18174

/-- Proof: `BinaryCover.exampleLower`. -/
def claim_example_lower : Prop :=
  ∀ {b : ℕ}, BinaryCover.Bound 4096 2048 13 b → 16402 ≤ b

/-- Proof: `BinaryCover.examplePlan`. -/
def claim_example_plan : Prop :=
  BinaryCover.Budget 4096 2048 13 1792

/-- Proof: `BinaryCover.exampleCharge`. -/
def claim_example_charge : Prop :=
  ∀ {E : ℕ}, BinaryCover.Budget 4096 2048 13 E → 377 ≤ E

/-- Proof: `BinaryCover.repair`. -/
def claim_local_cover : Prop :=
  ∀ {b : ℕ}, 0 < b → BinaryCover.Bound (36 * b) (32 * b) 13 29

/-- Proof: `BinaryCover.transfer`. -/
def claim_transfer : Prop :=
  ∀ {M r d l h : ℕ}, 0 < r → d ≤ r → 1 ≤ M → M ≤ 2 ^ r → 2 ^ l ∣ M →
    BinaryCover.Bound (M * 2 ^ (r - 1) + 2 ^ (r - 1)) (M * 2 ^ (r - 1)) (r + d + l) (1 + h) →
    BinaryCover.Budget (M * 2 ^ r) (M * 2 ^ (r - 1)) (r + d + l) (M * (2 ^ d - 1) * 2 ^ l * h)

/-- Proof: `BinaryCover.finiteBound`. -/
def claim_disjoint : Prop :=
  ∀ {M r d l : ℕ}, 0 < r → d ≤ r → r + d + l ≤ M → M ≤ 2 ^ r → 2 ^ l ∣ M →
    BinaryCover.Budget (M * 2 ^ r) (M * 2 ^ (r - 1)) (r + d + l) (M * (2 ^ d - 1) * 2 ^ l * (r + d +
    l))

/-- Proof: `BinaryCover.groupChoice`. -/
def claim_group_choice : Prop :=
  ∀ {m g : ℕ}, 3 ≤ g → g + 3 ≤ m →
    ∃ j : ℕ, 2 * j + (g - 1) ≤ m ∧ m + g - 1 ≤ g * 2 ^ j ∧ g * 2 ^ j < 2 * (m + g - 1)

/-- Proof: `BinaryCover.uniqueGroup`. -/
def claim_single_group : Prop :=
  ∀ {K : Type} [Field K] [Algebra BinaryCover.Bit K] {M d : ℕ}
      (f : BinaryCover.Word d →ₗ[BinaryCover.Bit] K) (s : Fin M → K),
    Function.Injective f → Function.Injective s →
    ∀ z : BinaryCover.Word d × K, z ≠ 0 → ∀ {i j : Fin M},
      BinaryCover.slope f s z i = 0 → BinaryCover.slope f s z j = 0 → i = j

/-- Proof: `BinaryCover.exceptionCount`. -/
def claim_exceptions : Prop :=
  ∀ {K : Type} [Field K] [Algebra BinaryCover.Bit K] {M d l : ℕ}
      (f : BinaryCover.Word d →ₗ[BinaryCover.Bit] K) (s : Fin M → K) (c : Fin M → BinaryCover.Word
    l) [DecidableEq K],
    (BinaryCover.exceptions f s c).card ≤ M * (2 ^ d - 1) * 2 ^ l

/-- Proof: `BinaryCover.sizeLimit`. -/
def claim_row_size : Prop :=
  ∀ {K : Type} [Field K] [Fintype K] [Algebra BinaryCover.Bit K] {M d l w : ℕ}
      (f : BinaryCover.Word d →ₗ[BinaryCover.Bit] K) (s : Fin M → K) (L : K →ₗ[BinaryCover.Bit]
    BinaryCover.Bit)
      (c : Fin M → BinaryCover.Word l) [DecidableEq K],
    Function.Injective f → Function.Injective s →
    (∀ u : BinaryCover.Word l, u ≠ 0 → ∀ b : BinaryCover.Bit,
      2 * (Finset.univ.filter fun i => BinaryCover.address u (c i) = b).card ≤ M) →
    (∃ y, L y = 1) → Fintype.card K = 2 * w →
    ∀ z : BinaryCover.Equation d l K, z ∈ BinaryCover.indices ((BinaryCover.Word d × K) ×
    BinaryCover.Word l) →
      (BinaryCover.side (BinaryCover.response f s L c z.1) z.2).card ≤ M * w + w ∧
      (z ∉ BinaryCover.exceptions f s c → (BinaryCover.side (BinaryCover.response f s L c z.1)
    z.2).card ≤ M * w)

/-- Proof: `BinaryCover.omitOne`. -/
def claim_one_omission : Prop :=
  ∀ {t w k : ℕ}, t * w ≤ k → BinaryCover.Bound (k + w) k t (1 + t)

/-- Proof: `BinaryCover.join`. -/
def claim_join : Prop :=
  ∀ {w a b t u h j : ℕ}, t ≤ a + w → u ≤ b + w →
    BinaryCover.Bound (a + w) a t h → BinaryCover.Bound (b + w) b u j →
    BinaryCover.Bound (a + b + w + w) (a + b + w) (t + u + 1) (h + j)

/-- Proof: `BinaryCover.inflate`. -/
def claim_inflate : Prop :=
  ∀ {n a t w k b : ℕ}, 0 < n → t ≤ n → n * w ≤ k + (n - a) * w →
    BinaryCover.Serves (Finset.univ : Finset (Fin n)) a t b →
    BinaryCover.Bound (k + (n - a) * w) k t b

/-- Proof: `BinaryCover.through`. -/
def claim_through : Prop :=
  ∀ {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {t : ℕ} (L : N → P → BinaryCover.Bit),
    Fintype.card N = 2 ^ t → (∀ n m p, L (n + m) p = L n p + L m p) →
    0 < t → ∀ T : Finset P, T.card = t →
      ∃ z ∈ BinaryCover.indices N, T ⊆ BinaryCover.side (L z.1) z.2

/-- Proof: `BinaryCover.link`. -/
def claim_link : Prop :=
  ∀ {X : Type} {U : Finset X} {k t b : ℕ},
    BinaryCover.Serves U k (t + 1) b → 0 < U.card →
    ∃ (V : Finset X) (c : ℕ), V.card + 1 = U.card ∧
      BinaryCover.Serves V (k - 1) t c ∧ U.card * c ≤ k * b

/-- Proof: `BinaryCover.strictHalf`. -/
def claim_strict_half : Prop :=
  ∀ {X : Type} {U : Finset X} {k t b : ℕ},
    BinaryCover.Serves U k t b → 2 * k < U.card → t ≤ k → 2 ^ (t + 1) ≤ b + 1

/-- Proof: `BinaryCover.lower`. -/
def claim_half : Prop :=
  ∀ {X : Type} {U : Finset X} {k t b : ℕ},
    BinaryCover.Serves U k t b → U.card = 2 * k → 2 ≤ t → t ≤ k →
    k < 2 ^ (t - 1) → 2 ^ (t + 1) ≤ b

/-- Proof: `BinaryCover.missing`. -/
def claim_missing : Prop :=
  ∀ {X : Type} {U : Finset X} {k t b : ℕ},
    BinaryCover.Serves U k t b → t ≤ k → k < U.card → t + 1 ≤ b

/-- Proof: `BinaryCover.localCharge`. -/
def claim_local_price : Prop :=
  ∀ {X : Type} {U : Finset X} {k e t b : ℕ},
    BinaryCover.Serves U k t (1 + b) → t ≤ k → U.card = k + e → 0 < e → e ≤ k →
    BinaryCover.cubic t * e ^ 2 ≤ k ^ 2 * b

/-- Proof: `BinaryCover.energy`. -/
def claim_moment : Prop :=
  ∀ {P N : Type} [Fintype P] [Fintype N] [AddCommGroup N] {k : ℕ},
    Fintype.card P = 2 * k → ∀ L : N → P → BinaryCover.Bit,
    (∀ n m p, L (n + m) p = L n p + L m p) →
    Fintype.card N * k ≤ 2 * ∑ n, BinaryCover.overload k (L n) ^ 2

/-- Proof: `BinaryCover.separateLower`. -/
def claim_price_sum : Prop :=
  ∀ {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N] {k t : ℕ},
    Fintype.card P = 2 * k → 0 < k → t ≤ k → ∀ L : N → P → BinaryCover.Bit,
    (∀ n m p, L (n + m) p = L n p + L m p) → ∀ a : N × BinaryCover.Bit → ℕ,
    BinaryCover.Separate L k t a →
    Fintype.card N * BinaryCover.cubic t ≤ 2 * k * (BinaryCover.cubic t + BinaryCover.extra a)

/-- Proof: `BinaryCover.System.free_insert`. -/
def claim_free : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
      (L : BinaryCover.System P N) {T : Finset P} {x : P},
    L.Free T → x ∉ L.hull T → L.Free (insert x T)

/-- Proof: `BinaryCover.System.capture`. -/
def claim_capture : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
      {k t : ℕ} {F : Finset (Finset P)} (L : BinaryCover.System P N),
    Fintype.card N = 2 ^ t → t ≤ Fintype.card P → BinaryCover.Covering F k t →
    ∀ {z : N × BinaryCover.Bit}, z.1 ≠ 0 → ∀ {T : Finset P},
      L.Free T → T ⊆ L.row z →
      ∃ B ∈ F, T ⊆ B ∧ (B ∈ L.edits F ∨ L.row z ⊆ B)

/-- Proof: `BinaryCover.System.wrong_le`. -/
def claim_wrong_size : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t : ℕ} {F : Finset (Finset P)} (L : BinaryCover.System P N),
    Fintype.card P = 2 * k → Fintype.card N = 2 ^ t →
    2 ≤ t → t ≤ k → k < 2 ^ (t - 1) → BinaryCover.Covering F k t →
    (L.wrong k).card ≤ (L.edits F).card

/-- Proof: `BinaryCover.System.hullBound`. -/
def claim_hull : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k D : ℕ} (L : BinaryCover.System P N), Fintype.card P = 2 * k → (L.wrong k).card ≤ D →
    ∀ T : Finset P, (L.hull T).card * (L.sol T).card ≤ 2 * k * (D + 1)

/-- Proof: `BinaryCover.System.smallHull`. -/
def claim_short_hull : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} (L : BinaryCover.System P N), Fintype.card P = 2 * k → Fintype.card N = 2 ^ t →
    (L.wrong k).card ≤ D → 64 * (D + 1) ^ 2 * 2 ^ (3 * s) ≤ 2 ^ t →
    ∀ {T : Finset P}, L.Free T → T.card ≤ 3 * s → 64 * (D + 1) * (L.hull T).card ≤ k

/-- Proof: `BinaryCover.System.advance`. -/
def claim_advance : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
      (L : BinaryCover.System P N) {G : Finset (Finset P)} {T A : Finset P} {i a b : ℕ},
    L.Free T → T ⊆ A →
    (∀ S : Finset P, L.Free S → S.card < T.card + i →
      0 < (A \ L.hull S).card ∧
      ∀ B ∈ G, a * ((A \ L.hull S) ∩ B).card ≤ b * (A \ L.hull S).card) →
    ∃ U : Finset P, L.Free U ∧ T ⊆ U ∧ U ⊆ A ∧ U.card = T.card + i ∧
      a ^ i * BinaryCover.System.hits G U ≤ b ^ i * BinaryCover.System.hits G T

/-- Proof: `BinaryCover.System.balanced`. -/
def claim_balance : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D → ∀ {z : N × BinaryCover.Bit}, z.1 ≠ 0 →
    16 * (L.row z).card < 17 * k

/-- Proof: `BinaryCover.System.meeting`. -/
def claim_meeting : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D →
    ∀ {z u : N × BinaryCover.Bit}, z.1 ≠ 0 → u.1 ≠ 0 → z ≠ u →
      32 * (L.row z ∩ L.row u).card < 19 * k

/-- Proof: `BinaryCover.System.packing`. -/
def claim_packing : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D →
    ∑ z ∈ BinaryCover.indices N, (L.near F k z).card ≤ F.card

/-- Proof: `BinaryCover.System.escapePrefix`. -/
def claim_prefix : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D → ∀ {z : N × BinaryCover.Bit}, z.1 ≠ 0 →
    ∃ T : Finset P, L.Free T ∧ T ⊆ L.row z ∧ T.card = s ∧ L.Paid F k z T

/-- Proof: `BinaryCover.System.retain`. -/
def claim_retain : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D →
    ∀ {z : N × BinaryCover.Bit} {T U : Finset P} {j e : ℕ}, L.Paid F k z T →
      (L.row z).card = k + e → k ≤ 32 * (D + 1) * e →
      L.Free U → T ⊆ U → U ⊆ L.row z → U.card + j ≤ 3 * s →
      j + 1 ≤ BinaryCover.System.hits (L.near F k z) U

/-- Proof: `BinaryCover.System.heavyPrice`. -/
def claim_heavy : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D → ∀ {z : N × BinaryCover.Bit}, z.1 ≠ 0 →
    ∀ {j e : ℕ}, 3 * j ≤ 2 * s → (L.row z).card = k + e →
      k ≤ 32 * (D + 1) * e →
      (2 * k) ^ 2 + j ^ 3 * e ^ 2 ≤ (2 * k) ^ 2 * (L.near F k z).card

/-- Proof: `BinaryCover.System.strongEnergy`. -/
def claim_energy_share : Prop :=
  ∀ {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D → 8 * k ≤ 3 * Fintype.card N →
    3 * (Fintype.card N - 2 * k) * k ≤ 8 * ∑ n ∈ Finset.univ.erase 0, L.strong k D n

/-- Proof: `BinaryCover.System.actualCost`. -/
def claim_actual : Prop :=
  ∀ {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N] [DecidableEq N]
      {k t s D : ℕ} {F : Finset (Finset P)} {L : BinaryCover.System P N},
    L.Control F k t s D →
    ∀ {j : ℕ}, 3 * j ≤ 2 * s → 8 * k ≤ 3 * Fintype.card N →
    32 * k * (2 ^ (t + 1) - 2) + 3 * j ^ 3 * (2 ^ t - 2 * k) ≤ 32 * k * F.card

end RefereeStatement
