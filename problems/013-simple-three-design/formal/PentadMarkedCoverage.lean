import PentadLayout
import PentadSquares

namespace Design16.PentadPilot

open Finset
open Design16.FourthOrder (Points)

/-- The six marked rows occupy the first six positions of the labeled layout. -/
def markedIndex (i : Fin 6) : Fin 11 := i.castLE (by decide)

/-- The five unmarked rows occupy the last five positions of the labeled layout. -/
def unmarkedIndex (e : Fin 5) : Fin 11 := ⟨6 + e.val, by omega⟩

@[simp] theorem markedIndex_val (i : Fin 6) : (markedIndex i).val = i.val := rfl

@[simp] theorem unmarkedIndex_val (e : Fin 5) : (unmarkedIndex e).val = 6 + e.val := rfl

/-- Disjoint marked and unmarked hole rows leave exactly two zero-layer blocks through the pair. -/
theorem PhysicalLayout.zero_pair_of_disjoint_rows {F : Finset Points} {K : Points}
    (L : PhysicalLayout F K) (p q : Fin 11)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (hp : 6 ≤ p.val) (hq : q.val < 6) (hd : Disjoint (L.row p) (L.row q)) :
    (throughLayer F K (insert (L.point p).val {(L.point q).val}) 0).card = 2 := by
  let A := holeRow F K (L.point p).val
  let B := holeRow F K (L.point q).val
  have hA : A.card = 2 := by
    rw [← L.row_eq_physical p, L.row_size p sz bal hk through,
      ite_eq_right (by omega : ¬p.val < 6)]
  have hB : B.card = 3 := by
    rw [← L.row_eq_physical q, L.row_size q sz bal hk through, ite_eq_left hq]
  have empty : (A ∩ B).card = 0 := by
    rw [← L.row_pair_eq_physical p q, disjoint_iff_inter_eq_empty.mp hd, card_empty]
  have hUnion : (A ∪ B).card = 5 := by
    have add := card_union_add_card_inter A B
    omega
  have eq : throughLayer F K (insert (L.point p).val {(L.point q).val}) 0 =
      layer F K 0 \ (A ∪ B) := by
    rw [throughLayer_eq]
    ext E
    by_cases hE : E ∈ layer F K 0 <;>
      simp [A, B, holeRow, hE, insert_subset_iff]
  have sub : A ∪ B ⊆ layer F K 0 := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [eq, card_sdiff_of_subset sub, (layer_profile F K sz bal hk through).1, hUnion]

private def markedPointEmbedding {F : Finset Points} {K : Points}
    (L : PhysicalLayout F K) : Fin 6 ↪ Fin 16 where
  toFun i := (L.point (markedIndex i)).val
  inj' := by
    intro i j h
    have eq := L.point.injective (Subtype.ext h)
    have values : (markedIndex i).val = (markedIndex j).val := congrArg Fin.val eq
    exact Fin.ext values

/-- Every unmarked row intersects at least three of the six labeled marked rows. -/
theorem PhysicalLayout.unmarked_marked_coverage {F : Finset Points} {K : Points}
    (L : PhysicalLayout F K) (e : Fin 5)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    3 ≤ ((univ : Finset (Fin 6)).filter
      (fun i => (L.row (unmarkedIndex e) ∩ L.row (markedIndex i)).Nonempty)).card := by
  classical
  let p := unmarkedIndex e
  let z := (L.point p).val
  let meet (i : Fin 6) := (L.row p ∩ L.row (markedIndex i)).Nonempty
  let missed := (univ : Finset (Fin 6)).filter (fun i => ¬ meet i)
  change 3 ≤ ((univ : Finset (Fin 6)).filter meet).card
  by_contra! few
  have partition : ((univ : Finset (Fin 6)).filter meet).card + missed.card = 6 := by
    simpa only [missed, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) meet
  obtain ⟨U, sub, four⟩ := exists_subset_card_eq (s := missed) (n := 4) (by omega)
  let S := U.map (markedPointEmbedding L)
  have cards : S.card = 4 := by simp [S, four]
  have outside (r : Fin 11) : (L.point r).val ∉ K := (mem_sdiff.mp (L.point r).property).2
  have hu : 6 ≤ p.val := by simp [p]
  have mark (i : Fin 6) : (markedIndex i).val < 6 := by simp
  have notMem : z ∉ S := by
    intro hz
    obtain ⟨i, _, eq⟩ := mem_map.mp hz
    have label : markedIndex i = p := L.point.injective (Subtype.ext eq)
    exact (Nat.not_lt_of_ge hu) (label ▸ mark i)
  have hK : Disjoint K (insert z S) := by
    apply disjoint_left.mpr
    intro q hqK hq
    rcases mem_insert.mp hq with eq | present
    · have hz : z ∈ K := eq ▸ hqK
      exact outside p hz
    · obtain ⟨i, _, rfl⟩ := mem_map.mp present
      exact outside (markedIndex i) hqK
  have unmarked : (throughLayer F K {z} 5).card = 0 := by
    change (throughLayer F K {(L.point p).val} 5).card = 0
    rw [L.singleton_top_count p, ite_eq_right (Nat.not_lt_of_ge hu)]
  have pairs (q : Fin 16) (hq : q ∈ S) :
      (throughLayer F K (insert z {q}) 0).card = 2 := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hq
    have absent := (mem_filter.mp (sub hi)).2
    have hd : Disjoint (L.row p) (L.row (markedIndex i)) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp absent)
    exact L.zero_pair_of_disjoint_rows p (markedIndex i) sz bal hk through hu (mark i) hd
  exact no_four_exterior_pairs F K z S sz bal hk hK notMem cards through unmarked pairs

/-- The two columns in an unmarked row have at least three marked incidences in total. -/
theorem PhysicalLayout.unmarked_marked_load {F : Finset Points} {K : Points}
    (L : PhysicalLayout F K) (e : Fin 5)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    3 ≤ ∑ c ∈ L.row (unmarkedIndex e), ((univ : Finset (Fin 6)).filter
      (fun i => c ∈ L.row (markedIndex i))).card := by
  classical
  let R := L.row (unmarkedIndex e)
  have swap :
      (∑ c ∈ R, ((univ : Finset (Fin 6)).filter (fun i => c ∈ L.row (markedIndex i))).card) =
        ∑ i : Fin 6, (R ∩ L.row (markedIndex i)).card := by
    calc
      _ = ∑ c ∈ R, ∑ i : Fin 6, if c ∈ L.row (markedIndex i) then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro c _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ i : Fin 6, ∑ c ∈ R, if c ∈ L.row (markedIndex i) then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
  have lower := sum_le_sum (s := (univ : Finset (Fin 6))) (f := fun i =>
    if (R ∩ L.row (markedIndex i)).Nonempty then 1 else 0)
    (g := fun i => (R ∩ L.row (markedIndex i)).card) (fun i _ => by
      split
      · exact card_pos.mpr (by assumption)
      · exact Nat.zero_le _)
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at lower
  change 3 ≤ ∑ c ∈ R, ((univ : Finset (Fin 6)).filter
      (fun i => c ∈ L.row (markedIndex i))).card
  rw [swap]
  exact (L.unmarked_marked_coverage e sz bal hk through).trans lower

end Design16.PentadPilot
