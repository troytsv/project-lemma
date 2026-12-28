import JointResult
import JointRays
import LatinRoundRay

/-!
# Problem 039 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `LatinCutoff.ordered_copies`. -/
def claim_cutoff_ordered_copies : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ S : Finset (LatinPhase.H m),
      LatinPhase.Stable Neg.neg S → LatinBridge.OrderedInput (LatinPhase.Copies S) m

/-- Proof: `LatinCutoff.copy_rate`. -/
def claim_cutoff_copy_rate : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ D : ℕ, D ≤ m^2 → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ,
          P ≤ p → p.Prime → 5 ≤ p →
          ∃ L : LatinRectangle.Rectangle (LatinPhase.B m * ((p - 1) / 2)) ((m^2 + D) * ((p - 1) /
    2)),
            (LatinRectangle.imbalance L : ℝ) / ((((m^2 + D) * ((p - 1) / 2)) : ℕ) : ℝ)^3 ≤ 5 *
    (LatinPhase.B m : ℝ) * D / (3 * ((m^2 + D : ℕ) : ℝ)^2) + ε

/-- Proof: `LatinCutoff.estimate14`. -/
def claim_cutoff_estimate14 : Prop :=
  open Filter in ∀ m : ℕ, 2 ≤ m → ∀ D : ℕ, D ≤ m^2 →
          Filter.limsup (fun p : ℕ => let n := ((m^2 + D) * ((p - 1) / 2));
            ENNReal.ofReal (sInf (Set.range (fun L : LatinRectangle.Rectangle (LatinPhase.B m * ((p
    - 1) / 2)) n =>
              (LatinRectangle.imbalance L : ℝ))) / (n : ℝ)^3))
            (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) ≤
          ENNReal.ofReal (5 * (LatinPhase.B m : ℝ) * D / (3 * ((m^2 + D : ℕ) : ℝ)^2))

/-- Proof: `LatinCutoff.uniform_order_iff`. -/
def claim_cutoff_uniform_order_iff : Prop :=
  ∀ {a : ℝ}, 0 < a →
          ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ a * n →
            (∀ L : LatinRectangle.Rectangle k n, c * (n : ℝ)^3 ≤ (LatinRectangle.imbalance L : ℝ)) ∧
            ∃ X : LatinRectangle.Rectangle k n, (LatinRectangle.imbalance X : ℝ) ≤ C * (n : ℝ)^3 ∧
            ∀ L : LatinRectangle.Rectangle k n,
              LatinRectangle.imbalance X ≤ LatinRectangle.imbalance L)
            ↔ a < (6 / Real.pi ^ 2))

/-- Proof: `LatinCutoff.lower_threshold`. -/
def claim_cutoff_lower_threshold : Prop :=
  open Filter in ∀ {a : ℝ}, 0 < a →
          ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
          (k : ℝ) ≤ a * n → ∀ L : LatinRectangle.Rectangle k n,
          c * (n : ℝ)^3 ≤ (LatinRectangle.imbalance L : ℝ)) ↔ a < (6 / Real.pi ^ 2))

/-- Proof: `LatinCutoff.endpoint`. -/
def claim_cutoff_endpoint : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧
          (6 / Real.pi ^ 2) - ε < (k : ℝ) / n ∧ (k : ℝ) / n < (6 / Real.pi ^ 2) ∧
          ∃ L : LatinRectangle.Rectangle k n, ((∑ x : Fin n, ∑ y : Fin n, if x < y then
      |(∑ i : Fin k, |((L.pos i x).val : ℚ) - (L.pos i y).val|) -
        k * ((n : ℚ) + 1) / 3| else 0 : ℚ) : ℝ) / (n : ℝ)^3 < ε

/-- Proof: `LatinCutoff.diagonal`. -/
def claim_cutoff_diagonal : Prop :=
  open scoped Topology in open Filter in
          ∃ (n k : ℕ → ℕ) (L : ∀ i, LatinRectangle.Rectangle (k i) (n i)),
          Tendsto n atTop atTop ∧ Tendsto k atTop atTop ∧
          (∀ i, 2 ≤ k i ∧ k i < n i ∧ (k i : ℝ) / n i < (6 / Real.pi ^ 2)) ∧
          Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 (6 / Real.pi ^ 2)) ∧
          Tendsto (fun i => (LatinRectangle.imbalance (L i) : ℝ) / (n i : ℝ)^3) atTop (𝓝 0)

/-- Proof: `LatinCutoff.equation15`. -/
def claim_cutoff_equation15 : Prop :=
  open Filter in ∀ {a : ℝ}, 1/2 ≤ a → a ≤ (6 / Real.pi ^ 2) → ((6 / Real.pi ^ 2) - a) / 12 ≤
    (Filter.liminf (fun n : ℕ => sInf {x : ℝ | ∃ k : ℕ,
      2 ≤ k ∧ (k : ℝ) ≤ a * n ∧ ∃ L : LatinRectangle.Rectangle k n,
      (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 = x}) atTop) ∧ (Filter.liminf (fun n : ℕ => sInf
    {x : ℝ | ∃ k : ℕ,
      2 ≤ k ∧ (k : ℝ) ≤ a * n ∧ ∃ L : LatinRectangle.Rectangle k n,
      (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 = x}) atTop) ≤ 5 / (3 * a) * ((6 / Real.pi ^ 2) -
    a)

/-- Proof: `LatinCutoff.upper15`. -/
def claim_cutoff_upper15 : Prop :=
  open Filter in ∀ {a : ℝ}, 1/2 ≤ a → a ≤ (6 / Real.pi ^ 2) → (Filter.liminf (fun n : ℕ => sInf {x :
    ℝ | ∃ k : ℕ,
      2 ≤ k ∧ (k : ℝ) ≤ a * n ∧ ∃ L : LatinRectangle.Rectangle k n,
      (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 = x}) atTop) ≤ 5 / (3 * a) * ((6 / Real.pi ^ 2) -
    a)

/-- Proof: `LatinCutoff.zero_from_cutoff`. -/
def claim_cutoff_zero_from_cutoff : Prop :=
  open Filter in ∀ {a : ℝ}, (6 / Real.pi ^ 2) ≤ a → (Filter.liminf (fun n : ℕ => sInf {x : ℝ | ∃ k :
    ℕ,
      2 ≤ k ∧ (k : ℝ) ≤ a * n ∧ ∃ L : LatinRectangle.Rectangle k n,
      (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 = x}) atTop) = 0

/-- Proof: `LatinCutoff.exact_two_thirds`. -/
def claim_cutoff_exact_two_thirds : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
          let k := 24 * ((p - 1) / 2); let n := 36 * ((p - 1) / 2);
          5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ ((p - 1) / 2) ≤ k ∧ 3 * k = 2 * n ∧ (k : ℝ) / n = 2/3 ∧
          ∃ L : LatinRectangle.Rectangle k n, (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 < ε

/-- Proof: `LatinCutoff.rational_ray`. -/
def claim_cutoff_rational_ray : Prop :=
  ∀ {u v : ℕ}, 0 < u → u < v → (6 / Real.pi ^ 2) < (u : ℝ) / v →
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧ k*v = n*u ∧
      (k : ℝ)/n = (u : ℝ)/v ∧ ∃ L : LatinRectangle.Rectangle k n,
      (LatinRectangle.imbalance L : ℝ) / (n : ℝ)^3 < ε

/-- Proof: `LatinCutoff.ordered_subsets`. -/
def claim_cutoff_ordered_subsets : Prop :=
  open LatinPhase in ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m →
       ∀ S : Finset (H m), ∀ [Nonempty ↥S], B m < S.card → Stable Neg.neg S →
    LatinBridge.OrderedInput ↥S m

/-- Proof: `LatinCutoff.fixed_ray`. -/
def claim_cutoff_fixed_ray : Prop :=
  open LatinRectangle LatinPhase in ∀ {u v : ℕ}, 0 < u → u < v → 6 / Real.pi ^ 2 < (u : ℝ) / v → ∀ M
    : ℕ, ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ u^2 ∣ m ∧ B m < C ∧ C < m^2 ∧ B m * v = C * u ∧ ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → let k := B m * ((p-1)/2); let n := C * ((p-1)/2); 5 ≤ p ∧ 2
    ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k*v = n*u ∧ (k : ℝ) / n = (u : ℝ) / v ∧ ⌊(u : ℝ)/v*n⌋₊ = k ∧ ⌈(u :
    ℝ)/v*n⌉₊ = k ∧ ∃ L : Rectangle k n, ((∑ x : Fin n, ∑ y : Fin n, if x < y then
   |(∑ i : Fin k, |((L.pos i x).val : ℚ) - (L.pos i y).val|) - k * ((n : ℚ) + 1) / 3| else 0 : ℚ) :
    ℝ) / (n : ℝ)^3 < ε

/-- Proof: `LatinCutoff.rounded`. -/
def claim_cutoff_rounded : Prop :=
  open LatinRectangle LatinPhase in ∀ {u v : ℕ}, 0 < u → u < v → 6 / Real.pi ^ 2 < (u : ℝ) / v → ∃ C
    : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → let n := C * ((p-1)/2); ∀ k :
    ℕ, k = ⌊(u : ℝ)/v*n⌋₊ ∨ k = ⌈(u : ℝ)/v*n⌉₊ → 2 ≤ k ∧ k < n ∧ k*v = n*u ∧ ∃ L : Rectangle k n,
    ((∑ x : Fin n, ∑ y : Fin n, if x < y then
   |(∑ i : Fin k, |((L.pos i x).val : ℚ) - (L.pos i y).val|) - k * ((n : ℚ) + 1) / 3| else 0 : ℚ) :
    ℝ) / (n : ℝ)^3 < ε

/-- Proof: `LatinRound.producer`. -/
def claim_producer : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀
    (m p C : ℕ) [NeZero m] [Fact p.Prime], 2 ≤ m → 5 ≤ p → m^96 ≤ p → B m < C → C ≤ 2*m^2 → ∀ U :
    Pack m C, let : Fintype U.E := U.finite; let : Nonempty U.E := U.ne; let : DecidableEq U.E :=
    U.decEq; let k := B m*((p-1)/2); let N := C*((p-1)/2); ∀ T : Finset (ZMod p), Transversal T → ∀
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols U.E T)) (draw : Fin k → U.E × Bool) (P :
    LatinGrid.Layout k N), (∀ i x y, rowKey U.z (LatinCalibration.maps p U.τ (draw i)) (r i).val (c
    x).val < rowKey U.z (LatinCalibration.maps p U.τ (draw i)) (r i).val (c y).val → P i x < P i y)
    → (m:ℝ)*p*(∑ x : Fin N, ∑ y : Fin N, if x < y then ∑ z : Fin N, (if z = x ∨ z = y then 0 else
    3*((univ.filter fun i : Fin k => (P i x < P i z ∧ P i z < P i y) ∨ (P i y < P i z ∧ P i z < P i
    x)).card:ℝ) - (k:ℝ))^2 else 0) ≤ 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*((2:ℝ)^20)^2*(Nat.log 2 p +
    (2:ℝ))^2

/-- Proof: `LatinRound.rounded`. -/
def claim_rounded : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in
    LatinActual.RoundedSmall ∧ LatinActual.RoundedRate

/-- Proof: `LatinRound.small`. -/
def claim_small : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, 1/2 ≤ a → a < 1 → ∀ η : ℝ, 0 < η → ∀ A : ℕ, ∃ k : ℕ, A < k ∧ ∃ s t : ℕ, k ≤ t ∧ t ≤ s ∧ s ≤
    t+1 ∧ s = ⌈(k:ℝ)/a⌉₊ ∧ t = ⌊(k:ℝ)/a⌋₊ ∧ ⌊a*(s:ℝ)⌋₊ = k ∧ ⌈a*(t:ℝ)⌉₊ = k ∧ ∃ X : Rectangle k s, ∃
    Y : Rectangle k t, (((∑ x : Fin s, ∑ y : Fin s, if x < y then |(∑ i : Fin k, |((X.pos i
    x).val:ℚ) - (X.pos i y).val|) - (k:ℚ)*((s:ℚ)+1)/3| else 0 : ℚ):ℝ)/(s:ℝ)^3) ≤ (2/3)*max
    ((6/Real.pi^2)-a) 0+η ∧ (((∑ x : Fin t, ∑ y : Fin t, if x < y then |(∑ i : Fin k, |((Y.pos i
    x).val:ℚ) - (Y.pos i y).val|) - (k:ℚ)*((t:ℚ)+1)/3| else 0 : ℚ):ℝ)/(t:ℝ)^3) ≤ (2/3)*max
    ((6/Real.pi^2)-a) 0+η

/-- Proof: `LatinRound.rate`. -/
def claim_rate : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) < a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∀ A : ℕ, ∃ k : ℕ, A < k ∧ ∃ s t : ℕ, k ≤ t ∧ t
    ≤ s ∧ s ≤ t+1 ∧ s = ⌈(k:ℝ)/a⌉₊ ∧ t = ⌊(k:ℝ)/a⌋₊ ∧ ⌊a*(s:ℝ)⌋₊ = k ∧ ⌈a*(t:ℝ)⌉₊ = k ∧ ∃ X :
    Rectangle k s, ∃ Y : Rectangle k t, (s:ℝ)*(((∑ x : Fin s, ∑ y : Fin s, if x < y then |(∑ i : Fin
    k, |((X.pos i x).val:ℚ) - (X.pos i y).val|) - (k:ℚ)*((s:ℚ)+1)/3| else 0 : ℚ):ℝ)/(s:ℝ)^3)^256 ≤ K
    ∧ (t:ℝ)*(((∑ x : Fin t, ∑ y : Fin t, if x < y then |(∑ i : Fin k, |((Y.pos i x).val:ℚ) - (Y.pos
    i y).val|) - (k:ℚ)*((t:ℚ)+1)/3| else 0 : ℚ):ℝ)/(t:ℝ)^3)^256 ≤ K

/-- Proof: `LatinRound.endpoint`. -/
def claim_endpoint : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ η
    : ℝ, 0 < η → ∀ A : ℕ, ∃ k : ℕ, A < k ∧ ∃ s t : ℕ, k ≤ t ∧ t ≤ s ∧ s ≤ t+1 ∧ s =
    ⌈(k:ℝ)/(6/Real.pi^2)⌉₊ ∧ t = ⌊(k:ℝ)/(6/Real.pi^2)⌋₊ ∧ ⌊(6/Real.pi^2)*(s:ℝ)⌋₊ = k ∧
    ⌈(6/Real.pi^2)*(t:ℝ)⌉₊ = k ∧ ∃ X : Rectangle k s, ∃ Y : Rectangle k t, (((∑ x : Fin s, ∑ y : Fin
    s, if x < y then |(∑ i : Fin k, |((X.pos i x).val:ℚ) - (X.pos i y).val|) - (k:ℚ)*((s:ℚ)+1)/3|
    else 0 : ℚ):ℝ)/(s:ℝ)^3) ≤ η ∧ (((∑ x : Fin t, ∑ y : Fin t, if x < y then |(∑ i : Fin k, |((Y.pos
    i x).val:ℚ) - (Y.pos i y).val|) - (k:ℚ)*((t:ℚ)+1)/3| else 0 : ℚ):ℝ)/(t:ℝ)^3) ≤ η

/-- Proof: `LatinRound.endpoint_arrays`. -/
def claim_endpoint_arrays : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ η
    : ℝ, 0 < η → ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ∀ A : ℕ, ∃ bound : ℕ, ∀ p : ℕ, bound ≤ p → p.Prime → let
    a : ℝ := 6/Real.pi^2; let m := modulus M p; let C := ⌈(B m:ℝ)/a⌉₊; let k := height m p; let
    price := 2*(B m:ℝ)*((C-m^2 : ℕ):ℝ)/(3*(C:ℝ)^2); 5 ≤ p ∧ 2 ≤ m ∧ m^96 ≤ p ∧ A < k ∧ (a ≤ a → m^2
    < C ∧ 0 < price) ∧ (a < a → C ≤ m^2 ∧ price = 0) ∧ Sizes a m p k (full C p) ∧ LatinActual.Ready
    a η ((2:ℝ)^20) m p q

/-- Proof: `LatinRound.paired`. -/
def claim_paired : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∀ A : ℕ, ∃ k : ℕ, A < k ∧ ∃ s
    t : ℕ, k ≤ t ∧ t ≤ s ∧ s ≤ t+1 ∧ s = ⌈(k:ℝ)/a⌉₊ ∧ t = ⌊(k:ℝ)/a⌋₊ ∧ ⌊a*(s:ℝ)⌋₊ = k ∧ ⌈a*(t:ℝ)⌉₊ =
    k ∧ ∃ X : Rectangle k s, ∃ Y : Rectangle k t, ((((∑ x : Fin s, ∑ y : Fin s, if x < y then |(∑ i
    : Fin k, |((X.pos i x).val:ℚ) - (X.pos i y).val|) - (k:ℚ)*((s:ℚ)+1)/3| else 0 : ℚ):ℝ)/(s:ℝ)^3) ≤
    η ∧ ((6/Real.pi^2) < a → (s:ℝ)*(((∑ x : Fin s, ∑ y : Fin s, if x < y then |(∑ i : Fin k,
    |((X.pos i x).val:ℚ) - (X.pos i y).val|) - (k:ℚ)*((s:ℚ)+1)/3| else 0 : ℚ):ℝ)/(s:ℝ)^3)^256 ≤ K))
    ∧ ((((∑ x : Fin t, ∑ y : Fin t, if x < y then |(∑ i : Fin k, |((Y.pos i x).val:ℚ) - (Y.pos i
    y).val|) - (k:ℚ)*((t:ℚ)+1)/3| else 0 : ℚ):ℝ)/(t:ℝ)^3) ≤ η ∧ ((6/Real.pi^2) < a → (t:ℝ)*(((∑ x :
    Fin t, ∑ y : Fin t, if x < y then |(∑ i : Fin k, |((Y.pos i x).val:ℚ) - (Y.pos i y).val|) -
    (k:ℚ)*((t:ℚ)+1)/3| else 0 : ℚ):ℝ)/(t:ℝ)^3)^256 ≤ K))

/-- Proof: `LatinRound.sequence`. -/
def claim_sequence : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∃ X : ∀ j : ℕ, Pair a K (1/((j:ℝ)+1)), (∀ j, 2
    ≤ (X j).k) ∧ (∀ j, (X j).s < (X (j+1)).k) ∧ StrictMono (fun j => (X j).k) ∧ StrictMono (fun j =>
    (X j).s) ∧ StrictMono (fun j => (X j).t)

/-- Proof: `LatinRound.slope`. -/
def claim_slope : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀
    {a : ℝ}, 0 ≤ a → ∀ {k n : ℕ → ℕ}, StrictMono n → (∀ j, 0 < n j) → (∀ j, ⌊a*(n j:ℝ)⌋₊ = k j ∨
    ⌈a*(n j:ℝ)⌉₊ = k j) → Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 a)

/-- Proof: `LatinRound.subsequence`. -/
def claim_subsequence : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∃ k s t : ℕ → ℕ, ∃ (F : ∀ j, Rectangle (k j)
    (s j)) (C : ∀ j, Rectangle (k j) (t j)), StrictMono k ∧ StrictMono s ∧ StrictMono t ∧ (∀ j, 2 ≤
    k j ∧ k j < t j ∧ t j ≤ s j ∧ s j ≤ t j+1 ∧ s j < k (j+1) ∧ s j = ⌈(k j:ℝ)/a⌉₊ ∧ t j = ⌊(k
    j:ℝ)/a⌋₊ ∧ ⌊a*(s j:ℝ)⌋₊ = k j ∧ ⌈a*(t j:ℝ)⌉₊ = k j ∧ (((∑ x : Fin (s j), ∑ y : Fin (s j), if x <
    y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F j).pos i y).val|) - ((k j):ℚ)*(((s
    j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧ (((∑ x : Fin (t j), ∑ y : Fin (t j), if
    x < y then |(∑ i : Fin (k j), |(((C j).pos i x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t
    j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧ ((6/Real.pi^2) < a → (s j:ℝ)*(((∑ x :
    Fin (s j), ∑ y : Fin (s j), if x < y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F
    j).pos i y).val|) - ((k j):ℚ)*(((s j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3)^256 ≤ K ∧ (t
    j:ℝ)*(((∑ x : Fin (t j), ∑ y : Fin (t j), if x < y then |(∑ i : Fin (k j), |(((C j).pos i
    x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t j):ℝ)^3)^256 ≤
    K)) ∧ Tendsto k atTop atTop ∧ Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto (fun j =>
    (k j:ℝ)/s j) atTop (𝓝 a) ∧ Tendsto (fun j => (k j:ℝ)/t j) atTop (𝓝 a) ∧ Tendsto (fun j => (((∑ x
    : Fin (s j), ∑ y : Fin (s j), if x < y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F
    j).pos i y).val|) - ((k j):ℚ)*(((s j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3)) atTop (𝓝 0) ∧
    Tendsto (fun j => (((∑ x : Fin (t j), ∑ y : Fin (t j), if x < y then |(∑ i : Fin (k j), |(((C
    j).pos i x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t
    j):ℝ)^3)) atTop (𝓝 0)

/-- Proof: `LatinRound.minimum`. -/
def claim_minimum : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀
    {k n : ℕ}, 0 < n → k ≤ n → ∃ M : Rectangle k n, (((∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i
    : Fin k, |((M.pos i x).val:ℚ) - (M.pos i y).val|) - (k:ℚ)*((n:ℚ)+1)/3| else 0 : ℚ):ℝ)/(n:ℝ)^3) =
    (sInf (Set.range (fun L : Rectangle k n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3) ∧ 0 ≤ (sInf
    (Set.range (fun L : Rectangle k n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3) ∧ ∀ X : Rectangle
    k n, (sInf (Set.range (fun L : Rectangle k n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3) ≤ (((∑
    x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |((X.pos i x).val:ℚ) - (X.pos i y).val|) -
    (k:ℚ)*((n:ℚ)+1)/3| else 0 : ℚ):ℝ)/(n:ℝ)^3)

/-- Proof: `LatinRound.minimum_subsequence`. -/
def claim_minimum_subsequence : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∃ k s t : ℕ → ℕ, StrictMono k ∧ StrictMono s ∧
    StrictMono t ∧ (∀ j, 2 ≤ k j ∧ k j < t j ∧ t j ≤ s j ∧ s j ≤ t j+1 ∧ s j < k (j+1) ∧ ⌊a*(s
    j:ℝ)⌋₊ = k j ∧ ⌈a*(t j:ℝ)⌉₊ = k j ∧ (sInf (Set.range (fun L : Rectangle (k j) (s j) =>
    (LatinRectangle.imbalance L:ℝ)))/((s j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧ (sInf (Set.range (fun L :
    Rectangle (k j) (t j) => (LatinRectangle.imbalance L:ℝ)))/((t j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧
    ((6/Real.pi^2) < a → (s j:ℝ)*(sInf (Set.range (fun L : Rectangle (k j) (s j) =>
    (LatinRectangle.imbalance L:ℝ)))/((s j):ℝ)^3)^256 ≤ K ∧ (t j:ℝ)*(sInf (Set.range (fun L :
    Rectangle (k j) (t j) => (LatinRectangle.imbalance L:ℝ)))/((t j):ℝ)^3)^256 ≤ K)) ∧ Tendsto (fun
    j => (sInf (Set.range (fun L : Rectangle (⌊a*(s j:ℝ)⌋₊) (s j) => (LatinRectangle.imbalance
    L:ℝ)))/((s j):ℝ)^3)) atTop (𝓝 0) ∧ Tendsto (fun j => (sInf (Set.range (fun L : Rectangle (⌈a*(t
    j:ℝ)⌉₊) (t j) => (LatinRectangle.imbalance L:ℝ)))/((t j):ℝ)^3)) atTop (𝓝 0)

/-- Proof: `LatinRound.bounds`. -/
def claim_bounds : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, 1/2 ≤ a → a < 1 → let z := (2/3)*max ((6/Real.pi^2)-a) 0; (0 ≤ (liminf (fun n : ℕ => (sInf
    (Set.range (fun L : Rectangle (⌊a*(n:ℝ)⌋₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3))
    atTop) ∧ (liminf (fun n : ℕ => (sInf (Set.range (fun L : Rectangle (⌊a*(n:ℝ)⌋₊) n =>
    (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3)) atTop) ≤ z) ∧ (0 ≤ (liminf (fun n : ℕ => (sInf
    (Set.range (fun L : Rectangle (⌈a*(n:ℝ)⌉₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3))
    atTop) ∧ (liminf (fun n : ℕ => (sInf (Set.range (fun L : Rectangle (⌈a*(n:ℝ)⌉₊) n =>
    (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3)) atTop) ≤ z)

/-- Proof: `LatinRound.vanishing`. -/
def claim_vanishing : Prop :=
  open Filter Finset LatinGrowth LatinPhase LatinRectangle LatinRound in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → (liminf (fun n : ℕ => (sInf (Set.range (fun L : Rectangle
    (⌊a*(n:ℝ)⌋₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3)) atTop) = 0 ∧ (liminf (fun n : ℕ =>
    (sInf (Set.range (fun L : Rectangle (⌈a*(n:ℝ)⌉₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3))
    atTop) = 0

end RefereeStatement
