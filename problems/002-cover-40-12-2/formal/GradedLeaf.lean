import GradedPrice

namespace CoverForty.GradedPrice
open Finset Incidence PriceCertificate

theorem total_rank_excess_le_twenty {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (∑ x : Point, (rank B x - 4)) ≤ 20 := by
  have addition (x : Point) : rank B x = (rank B x - 4) + 4 := by
    have h := min_rank cap cov x
    omega
  have total := sum_le_sum (s := (univ : Finset Block)) (fun i _ => cap i)
  rw [← total_rank] at total
  conv at total => lhs; arg 2; intro x; rw [addition x]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at total
  omega

theorem high_card_le_twenty {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (S : Finset Point) :
    (S.filter (fun x => 4 < rank B x)).card ≤ 20 := by
  have charge (x : Point) (hx : x ∈ S.filter (fun x => 4 < rank B x)) :
      1 ≤ rank B x - 4 := by have := (mem_filter.mp hx).2; omega
  have used := sum_le_sum charge
  have upper := sum_le_sum_of_subset (f := fun x => rank B x - 4)
    (subset_univ (S.filter (fun x => 4 < rank B x)))
  have budget := total_rank_excess_le_twenty cap cov
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at used
  exact used.trans (upper.trans budget)

def gradedCost {d : ℕ} (anchors : Fin d → Finset Block)
    (cp : Block → ℕ) (ep : Fin d → ℕ) (rp : ℕ) (R : Finset Block) : ℕ :=
  priceCost anchors cp ep R + rp * (R.card - 4)

theorem gradedCost_mono {d : ℕ} (anchors : Fin d → Finset Block)
    (cp : Block → ℕ) (ep : Fin d → ℕ) (rp : ℕ) {R T : Finset Block} (sub : R ⊆ T) :
    gradedCost anchors cp ep rp R ≤ gradedCost anchors cp ep rp T :=
  Nat.add_le_add (BranchPrice.priceCost_mono anchors cp ep sub)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card sub) _))

/-- Compute a residual price bound by charging the fixed physical points
against the all-point budgets. -/
theorem residual_graded_price_bound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d : ℕ} (anchor : Fin d → Point)
    (anchorLow : ∀ j, rank B (anchor j) = 4)
    (cp : Block → ℕ) (ep : Fin d → ℕ) (rp : ℕ) (F : Finset Point) :
    let bill := gradedCost (fun j => row B (anchor j)) cp ep rp
    (∑ x ∈ univ \ F, bill (row B x)) +
      (∑ x ∈ F, bill (row B x)) ≤
      (∑ i, cp i * 12) + (∑ j, ep j * 8) + rp*20 := by
  dsimp only
  have costs := all_point_price_bound cap cov anchor anchorLow cp ep
  have excess := Nat.mul_le_mul_left rp (total_rank_excess_le_twenty cap cov)
  have dis : Disjoint ((univ : Finset Point) \ F) F := disjoint_left.mpr (by simp)
  rw [← sum_union dis,
    sdiff_union_of_subset (subset_univ _)]
  unfold gradedCost
  simp only [sum_add_distrib,← mul_sum]
  exact add_le_add costs excess

/-- Rank-four deficits can be charged once per candidate type. Every
rank above four must meet the full unit price. -/
theorem graded_leaf_contradiction {B : Blocks} (S : Finset Point)
    (minRank : ∀ x ∈ S, 4 ≤ rank B x)
    (unique : Set.InjOn (row B) {x | x ∈ S ∧ rank B x = 4})
    (lowPool : Finset (Finset Block)) (bill : Finset Block → ℕ) (unit capacity : ℕ)
    (coversLow : ∀ x ∈ S, rank B x = 4 → row B x ∈ lowPool)
    (paysHigh : ∀ x ∈ S, 4 < rank B x → unit ≤ bill (row B x))
    (total : ∑ x ∈ S, bill (row B x) ≤ capacity)
    (shortfall : capacity + (∑ T ∈ lowPool, (unit - bill T)) < S.card * unit) : False := by
  classical
  let lows := S.filter (fun x => rank B x = 4)
  have rankSplit (x : Point) (hx : x ∈ S) : rank B x = 4 ∨ 4 < rank B x := by
    have := minRank x hx
    omega
  have pay (x : Point) (hx : x ∈ S) :
      unit ≤ bill (row B x) + (if x ∈ lows then unit - bill (row B x) else 0) := by
    rcases rankSplit x hx with lo | hi
    · simp only [show x ∈ lows from mem_filter.mpr ⟨hx,lo⟩,ite_true]
      omega
    · have := paysHigh x hx hi
      simp only [show x ∉ lows from fun h => (Nat.ne_of_gt hi) (mem_filter.mp h).2,ite_false,add_zero]
      exact this
  have combined := sum_le_sum pay
  have eqLows : S.filter (fun x => x ∈ lows) = lows := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hx⟩⟩
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at combined
  rw [← sum_filter,eqLows] at combined
  have priceLow : (∑ x ∈ lows, (unit - bill (row B x))) ≤ ∑ T ∈ lowPool, (unit - bill T) := by
    rw [← sum_image (f := fun T => unit - bill T)
      (fun x hx y hy h => unique (mem_filter.mp hx) (mem_filter.mp hy) h)]
    apply sum_le_sum_of_subset
    intro T hT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
    exact coversLow x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  omega

/-- The twenty-unit rank budget also rules out a leaf with too few low types. -/
theorem graded_few_contradiction {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (S : Finset Point)
    (unique : Set.InjOn (row B) {x | x ∈ S ∧ rank B x = 4})
    (lowPool : Finset (Finset Block))
    (coversLow : ∀ x ∈ S, rank B x = 4 → row B x ∈ lowPool)
    (few : lowPool.card + 20 < S.card) : False := by
  classical
  let lows := S.filter (fun x => rank B x = 4)
  let highs := S.filter (fun x => 4 < rank B x)
  have high := high_card_le_twenty cap cov S
  have low : lows.card ≤ lowPool.card := by
    rw [← card_image_of_injOn (f := row B) (s := lows)
      (fun x hx y hy h => unique (mem_filter.mp hx) (mem_filter.mp hy) h)]
    apply card_le_card
    intro T hT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
    exact coversLow x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have union : lows ∪ highs = S := by
    ext x
    simp only [lows,highs,mem_union,mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      have r := min_rank cap cov x
      by_cases e : rank B x = 4
      · exact Or.inl ⟨hx,e⟩
      · exact Or.inr ⟨hx,by omega⟩
  have dis : Disjoint lows highs := disjoint_left.mpr fun x hx hy => by
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    omega
  have sum := card_union_of_disjoint dis
  rw [union] at sum
  change highs.card ≤ 20 at high
  omega

#print axioms graded_leaf_contradiction
#print axioms graded_few_contradiction
end CoverForty.GradedPrice
