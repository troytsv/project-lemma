import Scaled

open Finset
open scoped BigOperators
namespace CoverForty

/-- A cross-pair cover with m indexed blocks. A block consists of subsets of the
two disjoint sides, so its size is the sum of their cardinalities. -/
def BipartiteCover (a b k m : ℕ) : Prop :=
  ∃ (X : Fin m → Finset (Fin a)) (Y : Fin m → Finset (Fin b)),
    (∀ i, (X i).card + (Y i).card ≤ k) ∧
    (∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i)

/-- The side-subset formulation is equivalent to using subsets of a disjoint union. -/
theorem bipartiteCover_iff_disjSum (a b k m : ℕ) :
    BipartiteCover a b k m ↔
      ∃ B : Fin m → Finset (Fin a ⊕ Fin b),
        (∀ i, (B i).card ≤ k) ∧
        (∀ x y, ∃ i, Sum.inl x ∈ B i ∧ Sum.inr y ∈ B i) := by
  constructor
  · rintro ⟨X, Y, cap, cover⟩
    refine ⟨fun i => (X i).disjSum (Y i), ?_, ?_⟩
    · simpa only [card_disjSum] using cap
    · simpa only [inl_mem_disjSum, inr_mem_disjSum] using cover
  · rintro ⟨B, cap, cover⟩
    refine ⟨fun i => (B i).toLeft, fun i => (B i).toRight, ?_, ?_⟩
    · simpa only [card_toLeft_add_card_toRight] using cap
    · simpa only [mem_toLeft, mem_toRight] using cover

theorem scaled_bipartite_lower (n m : ℕ) (hn : 0 < n)
    (cover : BipartiteCover (16*n) (20*n) (12*n) m) : 9 ≤ m := by
  classical
  obtain ⟨X, Y, capacity, cross⟩ := cover
  let R (i : Fin m) := (X i) ×ˢ (Y i)
  have contained : (univ : Finset (Fin (16*n) × Fin (20*n))) ⊆ univ.biUnion R := by
    rintro ⟨x, y⟩ _
    obtain ⟨i, hx, hy⟩ := cross x y
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr ⟨hx, hy⟩⟩
  have area := (card_le_card contained).trans card_biUnion_le
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, R, card_product] at area
  have bound (i : Fin m) : (X i).card * (Y i).card ≤ 36*n^2 := by
    have cap : ((X i).card : ℤ) + (Y i).card ≤ 12*(n : ℤ) := by
      exact_mod_cast capacity i
    have hc := mul_nonneg (show 0 ≤ 12*(n : ℤ) - ((X i).card + (Y i).card) by linarith)
      (show 0 ≤ 12*(n : ℤ) + ((X i).card + (Y i).card) by positivity)
    have hb : ((X i).card : ℤ) * (Y i).card ≤ 36*(n : ℤ)^2 := by
      nlinarith [sq_nonneg (((X i).card : ℤ) - (Y i).card)]
    exact_mod_cast hb
  have hsum := sum_le_sum (s := (univ : Finset (Fin m))) fun i _ => bound i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  by_contra! hm
  have hcap := Nat.mul_le_mul_right (36*n^2) (show m ≤ 8 by omega)
  have hpositive : 0 < n^2 := pow_pos hn _
  nlinarith [area.trans (hsum.trans hcap)]

theorem scaled_bipartite_nine_rigidity (n : ℕ) (hn : 0 < n)
    (X : Fin 9 → Finset (Fin (16*n))) (Y : Fin 9 → Finset (Fin (20*n)))
    (cap : ∀ i, (X i).card + (Y i).card ≤ 12*n)
    (cover : ∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) :
    (3 ∣ n) ∧ ∀ i, 3*(X i).card = 16*n ∧ 3*(Y i).card = 20*n :=
  scaled_nine_rigidity n hn X Y cap cover

/-- Every cross pair in a nine-block cover lies in exactly one block. -/
theorem scaled_bipartite_nine_unique (n : ℕ) (hn : 0 < n)
    (X : Fin 9 → Finset (Fin (16*n))) (Y : Fin 9 → Finset (Fin (20*n)))
    (cap : ∀ i, (X i).card + (Y i).card ≤ 12*n)
    (cover : ∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) :
    ∀ x y, ∃! i, x ∈ X i ∧ y ∈ Y i := by
  classical
  obtain ⟨⟨t, rfl⟩, sizes⟩ := scaled_bipartite_nine_rigidity n hn X Y cap cover
  let P := Fin (16*(3*t)) × Fin (20*(3*t))
  let R (i : Fin 9) := (X i) ×ˢ (Y i)
  let f : (Σ i, ↥(R i)) → P := fun p => p.2.val
  have sameCard : Fintype.card (Σ i, ↥(R i)) = Fintype.card P := by
    have left (i : Fin 9) : (X i).card = 16*t := by have := (sizes i).1; omega
    have right (i : Fin 9) : (Y i).card = 20*t := by have := (sizes i).2; omega
    simp only [Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fin, P, R, card_product, left, right, sum_const, card_univ, nsmul_eq_mul]
    ring
  have onto : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨i, hx, hy⟩ := cover x y
    exact ⟨⟨i, ⟨(x,y), mem_product.mpr ⟨hx, hy⟩⟩⟩, rfl⟩
  have inj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq sameCard)).mpr onto
  intro x y
  obtain ⟨i, hx, hy⟩ := cover x y
  refine ⟨i, ⟨hx, hy⟩, fun j ⟨hx', hy'⟩ => ?_⟩
  have same := inj (show f ⟨j, ⟨(x,y), mem_product.mpr ⟨hx', hy'⟩⟩⟩ =
      f ⟨i, ⟨(x,y), mem_product.mpr ⟨hx, hy⟩⟩⟩ from rfl)
  exact congrArg Sigma.fst same

private def gridPart {r a size : ℕ} (e : Fin r × Fin a ≃ Fin size) (i : Fin r) :
    Finset (Fin size) :=
  univ.map ⟨fun x => e (i, x), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

private theorem gridPart_card {r a size : ℕ} (e : Fin r × Fin a ≃ Fin size) (i : Fin r) :
    (gridPart e i).card = a := by simp [gridPart]

private theorem mem_gridPart {r a size : ℕ} (e : Fin r × Fin a ≃ Fin size) (x : Fin size) :
    x ∈ gridPart e (e.symm x).1 := by
  exact mem_map.mpr ⟨(e.symm x).2, mem_univ _, e.apply_symm_apply x⟩

private theorem bipartite_grid {r s a b left right k m : ℕ}
    (hx : r*a = left) (hy : s*b = right) (hm : r*s = m) (cap : a+b ≤ k) :
    BipartiteCover left right k m := by
  let ex : Fin r × Fin a ≃ Fin left := finProdFinEquiv.trans (finCongr hx)
  let ey : Fin s × Fin b ≃ Fin right := finProdFinEquiv.trans (finCongr hy)
  let ei : Fin r × Fin s ≃ Fin m := finProdFinEquiv.trans (finCongr hm)
  refine ⟨fun i => gridPart ex (ei.symm i).1, fun i => gridPart ey (ei.symm i).2, ?_, ?_⟩
  · intro i
    simpa only [gridPart_card] using cap
  · intro x y
    refine ⟨ei ((ex.symm x).1, (ey.symm y).1), ?_⟩
    simpa using And.intro (mem_gridPart ex x) (mem_gridPart ey y)

theorem scaled_bipartite_nine (n : ℕ) (h : 3 ∣ n) :
    BipartiteCover (16*n) (20*n) (12*n) 9 := by
  obtain ⟨t, rfl⟩ := h
  exact bipartite_grid (r := 3) (s := 3) (a := 16*t) (b := 20*t)
    (by omega) (by omega) rfl (by omega)

theorem scaled_bipartite_ten (n : ℕ) :
    BipartiteCover (16*n) (20*n) (12*n) 10 :=
  bipartite_grid (r := 2) (s := 5) (a := 8*n) (b := 4*n)
    (by omega) (by omega) rfl (by omega)

/-- The indexed-block minimum at capacity 12n for all positive n. -/
theorem scaled_bipartite_exact (n : ℕ) (hn : 0 < n) :
    IsLeast {m : ℕ | BipartiteCover (16*n) (20*n) (12*n) m}
      (if 3 ∣ n then 9 else 10) := by
  by_cases divides : 3 ∣ n
  · simp only [ite_eq_left divides]
    exact ⟨scaled_bipartite_nine n divides, fun _ h => scaled_bipartite_lower n _ hn h⟩
  · simp only [ite_eq_right divides]
    refine ⟨scaled_bipartite_ten n, ?_⟩
    intro m h
    have lower := scaled_bipartite_lower n m hn h
    by_contra! small
    have : m = 9 := by omega
    subst m
    obtain ⟨X, Y, cap, cover⟩ : BipartiteCover (16*n) (20*n) (12*n) 9 := h
    exact divides (scaled_bipartite_nine_rigidity n hn X Y cap cover).1

#print axioms bipartiteCover_iff_disjSum
#print axioms scaled_bipartite_lower
#print axioms scaled_bipartite_nine_rigidity
#print axioms scaled_bipartite_nine_unique
#print axioms scaled_bipartite_nine
#print axioms scaled_bipartite_ten
#print axioms scaled_bipartite_exact

end CoverForty
