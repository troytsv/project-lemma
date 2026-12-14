module

public import Design013.OutsideMoment
public import Design013.SixExteriorCounts

@[expose] public section

open Finset
namespace Design16.FourthOrder

/-- The four-trace profile with split zero-traces and endpoint-free one- and four-traces is impossible. -/
theorem no_six_symmetric_four (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y)
    (high : ∀ B ∈ F, 4 < (K ∩ B).card → B = insert x K ∨ B = insert y K)
    (zero : ∀ B ∈ F, (K ∩ B).card = 0 → (x ∈ B ↔ y ∉ B))
    (one : ∀ B ∈ F, (K ∩ B).card = 1 → x ∉ B ∧ y ∉ B)
    (four : ∀ B ∈ F, (K ∩ B).card = 4 → x ∉ B ∧ y ∉ B)
    (two : ∀ B ∈ F, (K ∩ B).card = 2 → x ∈ B ∨ y ∈ B) : False := by
  let Z := (univ : Points) \ insert x (insert y K)
  let S := F.filter fun B => ({x,y} : Points) ⊆ B ∧ (K ∩ B).card = 2
  have count_zero (R : Points) (j : ℕ)
      (hn : ∀ B ∈ F, R ⊆ B → (K ∩ B).card ≠ j) : outside_count F K R j = 0 := by
    apply card_eq_zero.mpr
    ext B
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun h => hn B h.1 h.2.1 h.2.2
  have bounded (B : Points) (hB : B ∈ F) (u : Fin 16) (hu : u ∈ B)
      (huk : u ∉ K) (hux : u ≠ x) (huy : u ≠ y) : (K ∩ B).card ≤ 4 := by
    by_contra! h
    rcases high B hB h with rfl | rfl <;> simp_all
  have outside (u : Fin 16) (hu : u ∈ Z) : u ≠ x ∧ u ≠ y ∧ u ∉ K := by
    simpa [Z, not_or] using hu
  have xyBound (B : Points) (hB : B ∈ F) (hbx : x ∈ B) (hby : y ∈ B) :
      (K ∩ B).card ≤ 4 := by
    by_contra! h
    rcases high B hB h with rfl | rfl
    · simp [Ne.symm hxy, hy] at hby
    · simp [hxy, hx] at hbx
  have noZero := count_zero {x,y} 0 (fun B hb hs hz =>
    (zero B hb hz).mp (hs (by simp)) (hs (by simp)))
  have noOne (v u : Fin 16) (hv : v = x ∨ v = y) : outside_count F K {v,u} 1 = 0 := by
    apply count_zero
    intro B hb hs hj
    have h := one B hb hj
    rcases hv with rfl | rfl
    · exact h.1 (hs (by simp))
    · exact h.2 (hs (by simp))
  have noFour (v u : Fin 16) (hv : v = x ∨ v = y) : outside_count F K {v,u} 4 = 0 := by
    apply count_zero
    intro B hb hs hj
    have h := four B hb hj
    rcases hv with rfl | rfl
    · exact h.1 (hs (by simp))
    · exact h.2 (hs (by simp))
  have xyRow := outside_pair_moment F K x y sz bal hk hx hy hxy xyBound
  rw [noZero, noOne x y (Or.inl rfl), noFour x y (Or.inl rfl)] at xyRow
  have cardS : S.card = 12 := by
    change outside_count F K {x,y} 2 = 12
    omega
  have row (u : Fin 16) (hu : u ∈ Z) (v : Fin 16) (hv : v = x ∨ v = y) :
      outside_count F K {v,u} 2 + 3 * outside_count F K {v,u} 0 = 12 := by
    obtain ⟨hux, huy, huk⟩ := outside u hu
    have hvk : v ∉ K := by rcases hv with rfl | rfl <;> assumption
    have hvu : v ≠ u := by rcases hv with rfl | rfl <;> exact Ne.symm (by assumption)
    have h := outside_pair_moment F K v u sz bal hk hvk huk hvu
      (fun B hB _ hBu => bounded B hB u hBu huk hux huy)
    rw [noOne v u hv, noFour v u hv] at h
    omega
  have local_bound (u : Fin 16) (hu : u ∈ Z) : (S.filter (u ∈ ·)).card ≤ 3 := by
    obtain ⟨hux, huy, huk⟩ := outside u hu
    let X := F.filter fun B => ({x,u} : Points) ⊆ B ∧ (K ∩ B).card = 2
    let Y := F.filter fun B => ({y,u} : Points) ⊆ B ∧ (K ∩ B).card = 2
    have un : X ∪ Y = F.filter fun B => ({u} : Points) ⊆ B ∧ (K ∩ B).card = 2 := by
      ext B
      simp only [X, Y, mem_union, mem_filter, insert_subset_iff, singleton_subset_iff]
      constructor
      · tauto
      · intro h
        have ht := two B h.1 h.2.2
        tauto
    have it : X ∩ Y = S.filter (u ∈ ·) := by
      ext B
      simp only [X, Y, S, mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]
      tauto
    have cover := card_union_add_card_inter X Y
    rw [un, it] at cover
    change outside_count F K {u} 2 + (S.filter (u ∈ ·)).card =
      outside_count F K {x,u} 2 + outside_count F K {y,u} 2 at cover
    have xu := row u hu x (Or.inl rfl)
    have yu := row u hu y (Or.inr rfl)
    have up := outside_point_second_moment F K u sz bal hk huk
      (fun B hB hBu => bounded B hB u hBu huk hux huy)
    have triple : ({x,y,u} : Points).card = 3 := by simp [hxy, hux.symm, huy.symm]
    have tf : S.filter (u ∈ ·) ⊆ F.filter (({x,y,u} : Points) ⊆ ·) := by
      intro B h
      simp only [S, mem_filter, insert_subset_iff, singleton_subset_iff] at h ⊢
      tauto
    have le := card_le_card tf
    rw [bal _ triple] at le
    omega
  have three (B : Points) (hB : B ∈ S) : (B ∩ Z).card = 3 := by
    obtain ⟨hb, hs, ht⟩ := mem_filter.mp hB
    have h := exterior_trace_add B K x y hx hy hxy
    rw [inter_comm B K, ht, sz B hb] at h
    have hbx : x ∈ B := hs (by simp)
    have hby : y ∈ B := hs (by simp)
    norm_num [hbx, hby] at h
    exact h
  have total := trace_sum_of_card S Z 3 three
  rw [cardS] at total
  have le : (∑ u ∈ Z, (S.filter (u ∈ ·)).card) ≤ ∑ _u ∈ Z, 3 := sum_le_sum local_bound
  rw [sum_const, nsmul_eq_mul, exterior_card K x y hk hx hy hxy] at le
  omega

end Design16.FourthOrder
