import PentadExterior

namespace Design16.PentadPilot

open Finset
open Design16.FourthOrder (Points)

/-- The sum of the physical pair counts across the test points in a fixed layer. -/
def pairSum (F : Finset Points) (K : Points) (p : Fin 16) (S : Points) (j : ℕ) : ℕ :=
  ∑ q ∈ S, (throughLayer F K (insert p {q}) j).card

/-- The sum of squared test-set intersections in a fixed layer through p. -/
def squareSum (F : Finset Points) (K : Points) (p : Fin 16) (S : Points) (j : ℕ) : ℕ :=
  ∑ B ∈ throughLayer F K {p} j, (B ∩ S).card ^ 2

/-- The remaining triple budget after deducting the layer-zero counts. -/
def tripleRemainder (F : Finset Points) (K : Points) (p : Fin 16) (S : Points) : ℕ :=
  ∑ T ∈ S.powersetCard 2, (5 - (throughLayer F K (insert p T) 0).card)

/-- The sum of squares of the consecutive values with sum total. -/
def squareFloor (total count : ℕ) : ℕ :=
  let d := total / count
  let r := total % count
  (count - r) * d ^ 2 + r * (d + 1) ^ 2

private theorem affine_square_bound (x d : ℕ) :
    (2 * d + 1) * x ≤ x ^ 2 + d * (d + 1) := by
  have h : (0 : ℤ) ≤ ((x : ℤ) - d) * ((x : ℤ) - d - 1) := by
    by_cases hx : x ≤ d
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have e : (2 * (d : ℤ) + 1) * x ≤ (x : ℤ)^2 + (d : ℤ) * ((d : ℤ) + 1) := by
    nlinarith only [h]
  exact_mod_cast e

private theorem square_floor_affine (u n : ℕ) (hn : 0 < n) :
    squareFloor u n + n * (u / n) * (u / n + 1) = (2 * (u / n) + 1) * u := by
  let d := u / n
  let r := u % n
  have hr : r ≤ n := Nat.le_of_lt (Nat.mod_lt u hn)
  have split : n * d + r = u := by
    simpa [d, r, add_comm] using (Nat.mod_add_div u n)
  change (n-r)*d^2 + r*(d+1)^2 + n*d*(d+1) = (2*d+1)*u
  calc
    _ = ((n-r)+r)*d^2 + r*(2*d+1) + n*d*(d+1) := by ring
    _ = (2*d+1)*(n*d+r) := by rw [Nat.sub_add_cancel hr]; ring
    _ = _ := by rw [split]

/-- For a fixed sum of nonnegative integer values, consecutive values minimize the square sum. -/
theorem sum_square_floor_le {α : Type*} (A : Finset α) (x : α → ℕ) :
    squareFloor (∑ a ∈ A, x a) A.card ≤ ∑ a ∈ A, x a ^ 2 := by
  by_cases hA : A.card = 0
  · simp [card_eq_zero.mp hA, squareFloor]
  let d := (∑ a ∈ A, x a) / A.card
  have terms := sum_le_sum (s := A) (fun a _ => affine_square_bound (x a) d)
  have bound :
      (2*d+1) * (∑ a ∈ A, x a) ≤ (∑ a ∈ A, x a ^ 2) + A.card*d*(d+1) := by
    simpa [sum_add_distrib, mul_sum, mul_assoc] using terms
  have affine := square_floor_affine (∑ a ∈ A, x a) A.card (by omega)
  change squareFloor (∑ a ∈ A, x a) A.card + A.card*d*(d+1) = _ at affine
  rw [← affine] at bound
  exact Nat.le_of_add_le_add_right bound

private theorem count_through_insert (F : Finset Points) (K T : Points) (p : Fin 16) (j : ℕ) :
    (∑ B ∈ throughLayer F K {p} j, if T ⊆ B then (1 : ℕ) else 0) =
      (throughLayer F K (insert p T) j).card := by
  classical
  have eq : (throughLayer F K {p} j).filter (T ⊆ ·) = throughLayer F K (insert p T) j := by
    ext B
    simp only [throughLayer, layer, mem_filter, singleton_subset_iff, insert_subset_iff]
    tauto
  rw [← eq, card_eq_sum_ones, sum_filter]

/-- The first sum of test-set intersections is exactly the sum of pair incidences. -/
theorem exterior_first_sum (F : Finset Points) (K : Points) (p : Fin 16) (S : Points) (j : ℕ) :
    (∑ B ∈ throughLayer F K {p} j, (B ∩ S).card) = pairSum F K p S j := by
  classical
  calc
    _ = ∑ B ∈ throughLayer F K {p} j, ∑ q ∈ S, if q ∈ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro B _
      rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ q ∈ S, ∑ B ∈ throughLayer F K {p} j, if q ∈ B then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro q _
      simpa only [singleton_subset_iff] using count_through_insert F K {q} p j

private theorem exterior_choose_two_sum (F : Finset Points) (K : Points) (p : Fin 16)
    (S : Points) (j : ℕ) :
    (∑ B ∈ throughLayer F K {p} j, (B ∩ S).card.choose 2) =
      ∑ T ∈ S.powersetCard 2, (throughLayer F K (insert p T) j).card := by
  classical
  calc
    _ = ∑ B ∈ throughLayer F K {p} j, ∑ T ∈ S.powersetCard 2,
        if T ⊆ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro B _
      have eq : (B ∩ S).powersetCard 2 = (S.powersetCard 2).filter (· ⊆ B) := by
        ext T
        simp only [mem_powersetCard, mem_filter, subset_inter_iff]
        tauto
      rw [← card_powersetCard, eq, card_eq_sum_ones, sum_filter]
    _ = ∑ T ∈ S.powersetCard 2, ∑ B ∈ throughLayer F K {p} j,
        if T ⊆ B then (1 : ℕ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun T _ => count_through_insert F K T p j)

private theorem square_eq_add_choose (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  rw [Nat.choose_two_right, mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]
  cases n with
  | zero => decide
  | succ n => simp only [Nat.succ_sub_one]; ring

private theorem exterior_square_sum_one (F : Finset Points) (K : Points) (p : Fin 16)
    (S : Points) (j : ℕ) :
    squareSum F K p S j = pairSum F K p S j +
      2 * ∑ T ∈ S.powersetCard 2, (throughLayer F K (insert p T) j).card := by
  simp only [squareSum, square_eq_add_choose, sum_add_distrib, ← mul_sum]
  rw [exterior_first_sum, exterior_choose_two_sum]

/-- A triple disjoint from K spends its budget in layers zero, two and three. -/
theorem exterior_triple_counts (F : Finset Points) (K R : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hKR : Disjoint K R) (hr : R.card = 3)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    (throughLayer F K R 2).card + (throughLayer F K R 3).card =
      5 - (throughLayer F K R 0).card := by
  have vanish (j : ℕ) (h : (layer F K j).card = 0) : (throughLayer F K R j).card = 0 := by
    have sub : throughLayer F K R j ⊆ layer F K j := by
      intro B hB
      simp only [throughLayer, layer, mem_filter] at hB ⊢
      exact ⟨hB.1.1, hB.2⟩
    have le := card_le_card sub
    omega
  have h5 : throughLayer F K R 5 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro B hb
    rw [throughLayer, layer_five_eq_through _ K hk] at hb
    simp only [mem_filter] at hb
    have le := card_le_card (union_subset hb.2 hb.1.2)
    rw [card_union_of_disjoint hKR, hk, hr, sz _ hb.1.1] at le
    omega
  obtain ⟨_, z1, _, _, z4, _⟩ := layer_profile F K sz bal hk through
  have total := exterior_layer_moment F K R sz bal hk hKR 0 (by omega)
  simp [sum_range_succ, FourthOrder.multiplicity, hr, vanish 1 z1, vanish 4 z4, h5] at total
  omega

/-- The exact two-layer square count expressed by the pair and triple budgets. -/
theorem exterior_square_equation (F : Finset Points) (K : Points) (p : Fin 16) (S : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hK : Disjoint K (insert p S)) (hp : p ∉ S)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    squareSum F K p S 2 + squareSum F K p S 3 =
      pairSum F K p S 2 + pairSum F K p S 3 + 2 * tripleRemainder F K p S := by
  have tr :=
    calc
      (∑ T ∈ S.powersetCard 2, (throughLayer F K (insert p T) 2).card) +
          (∑ T ∈ S.powersetCard 2, (throughLayer F K (insert p T) 3).card) =
          ∑ T ∈ S.powersetCard 2,
            ((throughLayer F K (insert p T) 2).card + (throughLayer F K (insert p T) 3).card) :=
        (sum_add_distrib ..).symm
      _ = tripleRemainder F K p S := by
        apply sum_congr rfl
        intro T hT
        obtain ⟨sub, card⟩ := mem_powersetCard.mp hT
        have notMem : p ∉ T := fun h => hp (sub h)
        have hcard : (insert p T).card = 3 := by rw [card_insert_of_notMem notMem, card]
        exact exterior_triple_counts F K (insert p T) sz bal hk
          (hK.mono_right (insert_subset_insert p sub)) hcard through
  rw [exterior_square_sum_one, exterior_square_sum_one, ← tr]
  omega

/-- Every physical test set obeys the consecutive-value lower bound and exact triple sum. -/
theorem exterior_square_bound (F : Finset Points) (K : Points) (p : Fin 16) (S : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hK : Disjoint K (insert p S)) (hp : p ∉ S)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    squareFloor (pairSum F K p S 2) (throughLayer F K {p} 2).card +
        squareFloor (pairSum F K p S 3) (throughLayer F K {p} 3).card ≤
      pairSum F K p S 2 + pairSum F K p S 3 + 2 * tripleRemainder F K p S := by
  have branch (j : ℕ) :
      squareFloor (pairSum F K p S j) (throughLayer F K {p} j).card ≤ squareSum F K p S j := by
    rw [← exterior_first_sum]
    exact sum_square_floor_le (throughLayer F K {p} j) (fun B => (B ∩ S).card)
  rw [← exterior_square_equation F K p S sz bal hk hK hp through]
  exact Nat.add_le_add (branch 2) (branch 3)

private theorem throughLayer_subset_of_superset (F : Finset Points) (K R T : Points) (j : ℕ)
    (h : R ⊆ T) : throughLayer F K T j ⊆ throughLayer F K R j := by
  intro B hB
  simp only [throughLayer, layer, mem_filter] at hB ⊢
  exact ⟨⟨hB.1.1, h.trans hB.1.2⟩, hB.2⟩

/-- An unmarked exterior point cannot have four exterior pair counts equal to two in layer zero. -/
theorem no_four_exterior_pairs (F : Finset Points) (K : Points) (p : Fin 16) (S : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hK : Disjoint K (insert p S)) (hp : p ∉ S) (hs : S.card = 4)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (unmarked : (throughLayer F K {p} 5).card = 0)
    (two : ∀ q ∈ S, (throughLayer F K (insert p {q}) 0).card = 2) : False := by
  have subp : ({p} : Points) ⊆ insert p S := singleton_subset_iff.mpr (mem_insert_self p S)
  have single := exterior_singleton_counts F K {p} sz bal hk (hK.mono_right subp)
    (by simp) through
  dsimp at single
  have n0 : (throughLayer F K {p} 0).card = 5 := by omega
  have n2 : (throughLayer F K {p} 2).card = 20 := by omega
  have n3 : (throughLayer F K {p} 3).card = 10 := by omega
  have pairs (q : Fin 16) (hq : q ∈ S) :
      (throughLayer F K (insert p {q}) 2).card = 11 ∧
      (throughLayer F K (insert p {q}) 3).card = 1 := by
    have sub : ({q} : Points) ⊆ S := singleton_subset_iff.mpr hq
    have notMem : p ∉ ({q} : Points) := fun h => hp (sub h)
    have hcard : (insert p ({q} : Points)).card = 2 := by
      simp [card_insert_of_notMem notMem]
    have top := card_le_card (throughLayer_subset_of_superset F K {p} (insert p {q}) 5
      (singleton_subset_iff.mpr (mem_insert_self p {q})))
    have eq := exterior_pair_counts F K (insert p {q}) sz bal hk
      (hK.mono_right (insert_subset_insert p sub)) hcard through
    have zero := two q hq
    dsimp at eq
    omega
  have pair_const (j v : ℕ) (all : ∀ q ∈ S, (throughLayer F K (insert p {q}) j).card = v) :
      pairSum F K p S j = 4 * v := by
    calc
      _ = ∑ _q ∈ S, v := sum_congr rfl all
      _ = _ := by simp [hs]
  have u0 : pairSum F K p S 0 = 8 := pair_const 0 2 two
  have u2 : pairSum F K p S 2 = 44 := pair_const 2 11 (fun q hq => (pairs q hq).1)
  have u3 : pairSum F K p S 3 = 4 := pair_const 3 1 (fun q hq => (pairs q hq).2)
  have lower := exterior_square_bound F K p S sz bal hk hK hp through
  rw [u2, u3, n2, n3] at lower
  norm_num [squareFloor] at lower
  have choose_ge (n : ℕ) : n ≤ n.choose 2 + 1 := by
    have h := affine_square_bound n 1
    rw [square_eq_add_choose] at h
    omega
  have count_zero :=
    sum_le_sum (s := throughLayer F K {p} 0) (fun B _ => choose_ge (B ∩ S).card)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at count_zero
  rw [exterior_first_sum, exterior_choose_two_sum, u0, n0] at count_zero
  have upper :
      tripleRemainder F K p S +
        (∑ T ∈ S.powersetCard 2, (throughLayer F K (insert p T) 0).card) = 30 := by
    rw [tripleRemainder, ← sum_add_distrib]
    calc
      _ = ∑ _T ∈ S.powersetCard 2, 5 := by
        apply sum_congr rfl
        intro T hT
        obtain ⟨sub, card⟩ := mem_powersetCard.mp hT
        have hcard : (insert p T).card = 3 := by
          rw [card_insert_of_notMem (fun h => hp (sub h)), card]
        have incl : throughLayer F K (insert p T) 0 ⊆ F.filter (insert p T ⊆ ·) := by
          intro B hB
          exact (mem_filter.mp hB).1
        have le := card_le_card incl
        rw [bal _ hcard] at le
        exact Nat.sub_add_cancel le
      _ = _ := by norm_num [sum_const, nsmul_eq_mul, card_powersetCard, hs, Nat.choose]
  omega

end Design16.PentadPilot
