import Rectangle
import GridVariation
import ShortfallPSD

/-!
# Problem 011 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/upstream010/Rectangle.lean` for `Rectangle.pos` and
`imbalance`. See `formal/RankBridge.lean` for `rankGap`, `rankInterp`, and
`gridMoment`, and `formal/ShortfallPSD.lean` for `corrAt`.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `LatinTail.capped_nonneg`. -/
def claim_capped_line_negative_type : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → ℚ), (∑ u, x u) = 0 → ∀ h : ℕ, 0 ≤ -(∑ u, ∑ v, x u
    * x v * min |((p u).val : ℚ) - (p v).val| (h : ℚ))

/-- Proof: `LatinTail.two_row_finite`. -/
def claim_two_row_finite : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ L : LatinRectangle.Rectangle 2 n, let m : ℚ := ((n-2)/3 : ℕ); (n : ℚ)^3 - n -
    4*n*((n : ℚ)+1) + 2*(m^3-m) ≤ 12 * ∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin 2,
    |((L.pos i u).val : ℚ) - (L.pos i v).val|) - 2*((n : ℚ)+1)/3| else 0

/-- Proof: `LatinTail.two_row_eventual`. -/
def claim_two_row_eventual : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ L : LatinRectangle.Rectangle 2 n, (29/324-ε)*(n : ℚ)^3 ≤
    LatinRectangle.imbalance L

/-- Proof: `LatinTail.construction_bound`. -/
def claim_finite_nine_block_construction : Prop :=
  ∀ m : ℕ, 0 < m → ∃ L : LatinRectangle.Rectangle 2 (9*(2*m)), LatinRectangle.imbalance L ≤
    (256/2187:ℚ)*(9*(2*(m:ℚ)))^3 + 2*(9*(2*(m:ℚ)))^2

/-- Proof: `LatinTail.two_row_upper_frequently`. -/
def claim_arbitrarily_large_rectangles : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ B : ℕ, ∃ n ≥ B, ∃ L : LatinRectangle.Rectangle 2 n, LatinRectangle.imbalance L
    ≤ (256/2187+ε)*(n:ℚ)^3

/-- Proof: `LatinVariation.negative_grid`. -/
def claim_negative_grid_energy : Prop :=
  (∀ i, (∑ j, LatinVariation.signedGrid i j) = 0) ∧ (∀ j, (∑ i, LatinVariation.signedGrid i j) = 0)
    ∧ LatinVariation.gridEnergy LatinVariation.signedGrid = -2/3

/-- Proof: `LatinTail.upper_with_padding`. -/
def claim_finite_all_size_padding : Prop :=
  ∀ n : ℕ, 20 ≤ n → ∃ L : LatinRectangle.Rectangle 2 n, (∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑
    i : Fin 2, |((L.pos i u).val : ℚ) - (L.pos i v).val|) - 2*((n : ℚ)+1)/3| else 0) ≤
    (256/2187:ℚ)*(n:ℚ)^3 + 53*(n:ℚ)^2

/-- Proof: `LatinTail.two_row_interval_eventual`. -/
def claim_two_row_eventual_interval : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (∀ L : LatinRectangle.Rectangle 2 n, (29/324-ε)*(n:ℚ)^3 ≤
    LatinRectangle.imbalance L) ∧ (∃ L : LatinRectangle.Rectangle 2 n, LatinRectangle.imbalance L ≤
    (256/2187+ε)*(n:ℚ)^3)

/-- Proof: `LatinTail.shifted_minorant`. -/
def claim_short_distance_penalty : Prop :=
  ∀ a b h k t z : ℚ, t ≤ h+k → |z| ≤ 1 → -z*(a+min b h-t)+max (b-h) 0 ≤ |a+b-t| + 2*(if h < b then
    max (k-a) 0 else 0)

/-- Proof: `LatinTail.endpoint_penalty`. -/
def claim_endpoint_band_budget : Prop :=
  ∀ {n : ℕ} (p q : Equiv.Perm (Fin n)) (h k : ℕ), n ≤ 2*h → h ≤ n → (∑ u, ∑ v, if (h:ℚ) < |((q
    u).val:ℚ)-(q v).val| then max ((k:ℚ)-|((p u).val:ℚ)-(p v).val|) 0 else 0) ≤ ((n-h:ℕ):ℚ)*(k:ℚ)^2

/-- Proof: `LatinTail.shifted_finite_bound`. -/
def claim_shifted_physical_lower : Prop :=
  ∀ (n h k : ℕ) (L : LatinRectangle.Rectangle 2 n), n ≤ 2*h → h ≤ n → 2*((n:ℚ)+1)/3 ≤ (h:ℚ)+k → let
    m : ℚ := ((n-h:ℕ):ℚ); (n:ℚ)^3-n-4*n*((n:ℚ)+1)+2*(m^3-m)-12*m*(k:ℚ)^2 ≤ 12*(∑ u : Fin n, ∑ v :
    Fin n, if u < v then |(∑ i : Fin 2, |((L.pos i u).val:ℚ)-(L.pos i v).val|)-2*((n:ℚ)+1)/3| else
    0)

/-- Proof: `LatinTail.shifted_interval_eventual`. -/
def claim_shifted_eventual_interval : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (∀ L : LatinRectangle.Rectangle 2 n, (2999/32400-ε)*(n:ℚ)^3 ≤
    LatinRectangle.imbalance L) ∧ (∃ L : LatinRectangle.Rectangle 2 n, LatinRectangle.imbalance L ≤
    (256/2187+ε)*(n:ℚ)^3)

/-- Proof: `LatinFullKernel.normalized_shortfall_le`. -/
def claim_ordered_shortfall_normalization : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ L : LatinRectangle.Rectangle 2 n, (∑ u, ∑ v, max ((2:ℚ)/3 -
    LatinRectangle.distance L u v/n) 0)/(n:ℚ)^2 ≤ LatinRectangle.imbalance L/(n:ℚ)^3 +
    2*((n:ℚ)+1)/(3*(n:ℚ)^2)

/-- Proof: `LatinFullKernel.rankInterp_mean`. -/
def claim_rank_potential_average : Prop :=
  ∀ (v : ℕ → ℚ) (m q : ℕ), 0 < m → 0 < q → (∑ i : Fin (m*q), ∑ j : Fin (m*q),
    LatinFullKernel.rankInterp v q (LatinFullKernel.rankGap i.val j.val))/((m*q:ℕ):ℚ)^2 =
    LatinFullKernel.gridMoment m v + (v 0-v m)/(3*((m*q:ℕ):ℚ)^2)

/-- Proof: `LatinFullKernel.rank_product`. -/
def claim_physical_autocorrelation_products : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (k l : Fin 10) (x y : Fin (48*q) → Fin (48*q)), 0 ≤ ∑ i, ∑ j,
    LatinFullKernel.corrAt k q (LatinFullKernel.rankGap (x i).val (x j).val) *
    LatinFullKernel.corrAt l q (LatinFullKernel.rankGap (y i).val (y j).val)

/-- Proof: `LatinFullKernel.full_shortfall_bound`. -/
def claim_full_shortfall_physical : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ L : LatinRectangle.Rectangle 2 (48*q), let n := 48*q; (1047949:ℚ)/9600000 ≤
    (∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin 2, |((L.pos i u).val:ℚ)-(L.pos i
    v).val|)-2*((n:ℚ)+1)/3| else 0)/(n:ℚ)^3 + 2*((n:ℚ)+1)/(3*(n:ℚ)^2)

/-- Proof: `LatinFullKernel.full_shortfall_eventual`. -/
def claim_full_shortfall_cofinal : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ Q : ℕ, ∀ q ≥ Q, ∀ L : LatinRectangle.Rectangle 2 (48*q), (1047949:ℚ)/9600000-ε
    ≤ LatinRectangle.imbalance L/((48*q:ℕ):ℚ)^3

end RefereeStatement
