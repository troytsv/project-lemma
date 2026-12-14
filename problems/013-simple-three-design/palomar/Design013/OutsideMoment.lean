module

public import Design013.DisjointPair

@[expose] public section

open Finset
namespace Design16.FourthOrder

def outside_count (F : Finset Points) (K R : Points) (j : ℕ) : ℕ :=
  (F.filter fun B => R ⊆ B ∧ (K ∩ B).card = j).card

private theorem through_moment (F : Finset Points) (K R : Points) (j : ℕ)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hd : Disjoint K R) (hj : j + R.card ≤ 3) :
    (∑ B ∈ F.filter (R ⊆ ·), (K ∩ B).card.choose j) =
      K.card.choose j * multiplicity (j + R.card) := by
  calc
    _ = ∑ B ∈ F, (B ∩ K).card.choose j * (B ∩ R).card.choose R.card := by
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      by_cases hB : R ⊆ B
      · simp [hB, inter_comm K B]
      · have lt : (B ∩ R).card < R.card := by
          apply card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          exact ⟨inter_subset_right, fun eq => hB (eq ▸ inter_subset_left)⟩
        simp [hB, Nat.choose_eq_zero_of_lt lt]
    _ = _ := by
      simpa using Design16.DisjointPair.mixed_moment F sz bal K R hd j R.card hj

private theorem count_trace (F : Finset Points) (K R : Points) (j : ℕ) :
    (∑ B ∈ F.filter (R ⊆ ·), if (K ∩ B).card = j then (1 : ℕ) else 0) =
      outside_count F K R j := by
  rw [← sum_filter]
  simp [outside_count, filter_filter]

/-- A quadratic intersection moment for the blocks through a point outside the six-set. -/
theorem outside_point_moment (F : Finset Points) (K : Points) (p : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hp : p ∉ K)
    (bounded : ∀ B ∈ F, p ∈ B → (K ∩ B).card ≤ 4) :
    ((F.filter fun B => p ∈ B ∧ (K ∩ B).card = 1).card) +
      3 * ((F.filter fun B => p ∈ B ∧ (K ∩ B).card = 0).card) +
      ((F.filter fun B => p ∈ B ∧ (K ∩ B).card = 4).card) = 12 := by
  let G := F.filter (p ∈ ·)
  let trace (B : Points) := (K ∩ B).card
  have disj : Disjoint K ({p} : Points) := by simpa using hp
  have moment (j : ℕ) (hj : j + 1 ≤ 3) :
      (∑ B ∈ G, (trace B).choose j) = (6 : ℕ).choose j * multiplicity (j + 1) := by
    simpa [G, trace, hk] using through_moment F K {p} j sz bal disj (by simpa using hj)
  have m0 := moment 0 (by decide)
  have m1 := moment 1 (by decide)
  have m2 := moment 2 (by decide)
  norm_num [multiplicity, Nat.choose] at m0 m1 m2
  have count (j : ℕ) : (∑ B ∈ G, if trace B = j then (1 : ℕ) else 0) =
      (G.filter fun B => trace B = j).card := by
    rw [← sum_filter]
    simp
  have price (B : Points) (hB : B ∈ G) :
      3 + (trace B).choose 2 = 2 * trace B +
        ((if trace B = 1 then 1 else 0) + 3 * (if trace B = 0 then 1 else 0) +
          (if trace B = 4 then 1 else 0)) := by
    obtain ⟨hb, hpb⟩ := mem_filter.mp hB
    have cut : trace B ≤ 4 := bounded B hb hpb
    generalize trace B = j at *
    interval_cases j <;> decide
  have sum_price := sum_congr rfl price
  simp only [sum_add_distrib, ← mul_sum] at sum_price
  rw [count 1, count 0, count 4, sum_const, nsmul_eq_mul, m0, m1, m2] at sum_price
  simpa only [G, trace, filter_filter, and_comm] using (show
      (G.filter fun B => trace B = 1).card +
        3 * (G.filter fun B => trace B = 0).card +
        (G.filter fun B => trace B = 4).card = 12 by omega)

/-- A second quadratic identity in the same exterior point row. -/
theorem outside_point_second_moment (F : Finset Points) (K : Points) (p : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hp : p ∉ K)
    (bounded : ∀ B ∈ F, p ∈ B → (K ∩ B).card ≤ 4) :
    outside_count F K {p} 2 + 3 = 3 * (outside_count F K {p} 0 + outside_count F K {p} 4) := by
  have disj : Disjoint K ({p} : Points) := by simpa using hp
  have m0 := through_moment F K {p} 0 sz bal disj (by simp)
  have m1 := through_moment F K {p} 1 sz bal disj (by simp)
  have m2 := through_moment F K {p} 2 sz bal disj (by simp)
  norm_num [hk, multiplicity, Nat.choose] at m0 m1 m2
  have price (B : Points) (hB : B ∈ F.filter (({p} : Points) ⊆ ·)) :
      3 + 2 * (K ∩ B).card.choose 2 + (if (K ∩ B).card = 2 then 1 else 0) =
        3 * (K ∩ B).card +
        3 * ((if (K ∩ B).card = 0 then 1 else 0) + (if (K ∩ B).card = 4 then 1 else 0)) := by
    obtain ⟨hb, hpb⟩ := mem_filter.mp hB
    have cut := bounded B hb (singleton_subset_iff.mp hpb)
    generalize (K ∩ B).card = j at cut ⊢
    interval_cases j <;> decide
  have h := sum_congr rfl price
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [count_trace, count_trace, count_trace, sum_const, nsmul_eq_mul] at h
  simp only [Finset.singleton_subset_iff] at h
  rw [m0, m1, m2] at h
  omega

/-- The linear identity for a pair of exterior points, with traces of size at most four. -/
theorem outside_pair_moment (F : Finset Points) (K : Points) (p q : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hp : p ∉ K) (hq : q ∉ K) (hpq : p ≠ q)
    (bounded : ∀ B ∈ F, p ∈ B → q ∈ B → (K ∩ B).card ≤ 4) :
    outside_count F K {p,q} 2 + 3 * outside_count F K {p,q} 0 + 2 * outside_count F K {p,q} 1 =
      12 + outside_count F K {p,q} 4 := by
  have disj : Disjoint K ({p,q} : Points) := by simp [hp, hq]
  have m0 := through_moment F K {p,q} 0 sz bal disj (by simp [hpq])
  have m1 := through_moment F K {p,q} 1 sz bal disj (by simp [hpq])
  norm_num [hk, hpq, multiplicity, Nat.choose] at m0 m1
  have price (B : Points) (hB : B ∈ F.filter (({p,q} : Points) ⊆ ·)) :
      3 + ((if (K ∩ B).card = 4 then 1 else 0) : ℕ) =
        (K ∩ B).card + ((if (K ∩ B).card = 2 then 1 else 0) +
          3 * (if (K ∩ B).card = 0 then 1 else 0) + 2 * (if (K ∩ B).card = 1 then 1 else 0)) := by
    obtain ⟨hb, hpb⟩ := mem_filter.mp hB
    have cut := bounded B hb (hpb (by simp)) (hpb (by simp))
    generalize (K ∩ B).card = j at cut ⊢
    interval_cases j <;> decide
  have h := sum_congr rfl price
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [count_trace, count_trace, count_trace, count_trace, sum_const, nsmul_eq_mul, m0, m1] at h
  omega

end Design16.FourthOrder
