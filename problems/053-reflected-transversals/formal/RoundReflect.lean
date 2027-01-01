import ESStep

/-!
Paired compression for reflection. The original IDs are kept even when
their columns agree. Only the traces on U enter the mass calculation.
-/

namespace RoundReflect
open Finset CriticalJoin.ExactSparse
set_option autoImplicit false
universe u v
variable {X : Type u} {D : Type v}

-- Each ID owns one equation for the sum of its two coordinates.
-- The target equations use only the first coordinates.
private noncomputable def entry [DecidableEq X] [DecidableEq D] (G : D → Finset X) :
    (D ⊕ X) → (D ⊕ D) → ℝ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr p, .inl j => if p ∈ G j then 1 else 0
  | .inr _, .inr _ => 0

private theorem countSide (L : Finset D) (s t : D → ℝ) (b : ℝ)
    (nn : ∀ i ∈ L, 0 ≤ s i) (pair : ∀ i ∈ L, s i + t i = b + b) :
    L.card ≤ (L.filter fun i => 0 < s i).card +
      (L.filter fun i => t i = b + b).card := by
  have sub : (L.filter fun i => ¬ 0 < s i) ⊆ L.filter (fun i => t i = b + b) := by
    intro i hi
    obtain ⟨hL, hn⟩ := mem_filter.mp hi
    have z := le_antisymm (le_of_not_gt hn) (nn i hL)
    exact mem_filter.mpr ⟨hL, by simpa only [z, zero_add] using pair i hL⟩
  have eq := card_filter_add_card_filter_not (s := L) (fun i => 0 < s i)
  exact eq.symm.le.trans (Nat.add_le_add (Nat.le_refl _) (card_le_card sub))

private theorem splitLarge [DecidableEq X] [DecidableEq D]
    (L : Finset D) (G : D → Finset X) (U : Finset X) (b : ℝ) (hb : 0 ≤ b) :
    ∃ w : D → ℝ, (∀ i ∈ L, 0 ≤ w i) ∧
      (∀ p ∈ U, (∑ i ∈ L, if p ∈ G i then w i else 0) =
        ∑ i ∈ L, if p ∈ G i then b else 0) ∧
      L.card ≤ U.card + 2 * (L.filter fun i => w i = b + b).card := by
  have mat : ∀ r ∈ L.disjSum U, ∀ c ∈ L.disjSum L, 0 ≤ entry G r c := by
    rintro (i | p) _ (j | j) _
    · by_cases e : i = j <;> simp [entry, e]
    · by_cases e : i = j <;> simp [entry, e]
    · by_cases e : p ∈ G j <;> simp [entry, e]
    · exact le_rfl
  have hit : ∀ c ∈ L.disjSum L, ∃ r ∈ L.disjSum U, 0 < entry G r c := by
    rintro (i | i) hi
    · exact ⟨.inl i, inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi), by simp [entry]⟩
    · exact ⟨.inl i, inl_mem_disjSum.mpr (inr_mem_disjSum.mp hi), by simp [entry]⟩
  -- The better side for the count need not preserve a signed objective.
  obtain ⟨z, nn, _, rows, _, rigid⟩ :=
    compress (L.disjSum L) (L.disjSum U) (entry G) (fun _ => 0) (fun _ => b)
      mat hit (fun _ _ => hb)
  let wl (i : D) := z (.inl i)
  let wr (i : D) := z (.inr i)
  have nl : ∀ i ∈ L, 0 ≤ wl i := fun i hi => nn (.inl i) (inl_mem_disjSum.mpr hi)
  have nr : ∀ i ∈ L, 0 ≤ wr i := fun i hi => nn (.inr i) (inr_mem_disjSum.mpr hi)
  have pair (i : D) (hi : i ∈ L) : wl i + wr i = b + b := by
    have e := rows (.inl i) (inl_mem_disjSum.mpr hi)
    simpa only [sum_disjSum, entry, ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left hi]
      using e
  have rowL (p : X) (hp : p ∈ U) :
      (∑ i ∈ L, if p ∈ G i then wl i else 0) =
        ∑ i ∈ L, if p ∈ G i then b else 0 := by
    have e := rows (.inr p) (inr_mem_disjSum.mpr hp)
    simpa only [sum_disjSum, entry, ite_mul, one_mul, zero_mul, sum_const_zero, add_zero]
      using e
  have rowR (p : X) (hp : p ∈ U) :
      (∑ i ∈ L, if p ∈ G i then wr i else 0) =
        ∑ i ∈ L, if p ∈ G i then b else 0 := by
    have e : (∑ i ∈ L, if p ∈ G i then wl i else 0) +
        (∑ i ∈ L, if p ∈ G i then wr i else 0) =
        (∑ i ∈ L, if p ∈ G i then b else 0) +
        (∑ i ∈ L, if p ∈ G i then b else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      by_cases h : p ∈ G i
      · simpa only [ite_eq_left h] using pair i hi
      · simp only [ite_eq_right h]
    rw [rowL p hp] at e
    exact add_left_cancel e
  have support : ((L.disjSum L).filter fun c => 0 < z c) =
      (L.filter fun i => 0 < wl i).disjSum (L.filter fun i => 0 < wr i) := by
    refine Finset.ext ?_
    rintro (i | i)
    · simp only [mem_filter, inl_mem_disjSum, wl]
    · simp only [mem_filter, inr_mem_disjSum, wr]
  have size := rigid_size (L.disjSum L) (L.disjSum U) (entry G) z rigid
  rw [support, card_disjSum, card_disjSum] at size
  by_cases enough : L.card ≤ U.card + 2 * (L.filter fun i => wl i = b + b).card
  · exact ⟨wl, nl, rowL, enough⟩
  · have a := countSide L wl wr b nl pair
    have c := countSide L wr wl b nr (fun i hi => (add_comm _ _).trans (pair i hi))
    exact ⟨wr, nr, rowR, by omega⟩

private theorem extendSum [DecidableEq D] {A L : Finset D} (sub : L ⊆ A)
    (w : D → ℝ) (b : ℝ) (f : D → ℝ → ℝ)
    (eq : (∑ i ∈ L, f i (w i)) = ∑ i ∈ L, f i b) :
    (∑ i ∈ A, f i (if i ∈ L then w i else b)) = ∑ i ∈ A, f i b := by
  rw [← sum_sdiff (f := fun i => f i (if i ∈ L then w i else b)) sub,
    ← sum_sdiff (f := fun i => f i b) sub]
  refine congrArg₂ (fun x y : ℝ => x + y) (sum_congr rfl ?_) (Eq.trans (sum_congr rfl ?_) eq)
  · intro i hi
    rw [ite_eq_right (mem_sdiff.mp hi).2]
  · intro i hi
    rw [ite_eq_left hi]

/-- At constant positive frequency h, reflect just the IDs of positive
trace size d. The other IDs retain their original weight, even at empty
traces. The count avoids truncated subtraction and half-integer rounding. -/
theorem weigh [DecidableEq X] [DecidableEq D]
    (A : Finset D) (G : D → Finset X) (U : Finset X)
    {d h : ℕ} (hd : 0 < d) (hh : 0 < h)
    (freq : ∀ p ∈ U, (A.filter fun i => p ∈ G i).card = h) :
    ∃ x : D → ℝ, (∀ i ∈ A, 0 ≤ x i) ∧
      (∀ p ∈ U, (∑ i ∈ A, if p ∈ G i then x i else 0) = 1) ∧
      (∑ i ∈ A, x i) = (A.card : ℝ) / h ∧
      (A.filter fun i => (G i ∩ U).card = d).card ≤ U.card +
        2 * (A.filter fun i => (G i ∩ U).card = d ∧ x i = 2 / (h : ℝ)).card := by
  let L := A.filter fun i => (G i ∩ U).card = d
  have sub : L ⊆ A := filter_subset _ _
  let b : ℝ := 1 / (h : ℝ)
  have ph : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hb : 0 ≤ b := div_nonneg zero_le_one ph.le
  obtain ⟨w, nn, rows, many⟩ := splitLarge L G U b hb
  -- Summing only the target rows recovers d times the mass on L.
  have traceSum (y : D → ℝ) :
      (∑ p ∈ U, ∑ i ∈ L, if p ∈ G i then y i else 0) =
        (d : ℝ) * ∑ i ∈ L, y i := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have di : (G i ∩ U).card = d := (mem_filter.mp hi).2
    rw [sum_ite_mem U (G i) (fun _ => y i), inter_comm U, sum_const, nsmul_eq_mul, di]
  have total : (∑ i ∈ L, w i) = ∑ _i ∈ L, b := by
    have pd : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    apply mul_left_cancel₀ pd.ne'
    rw [← traceSum w, ← traceSum (fun _ => b)]
    exact sum_congr rfl rows
  let x (i : D) := if i ∈ L then w i else b
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i _
    unfold x
    split
    · exact nn i (by assumption)
    · exact hb
  · intro p hp
    refine (extendSum sub w b (fun i z => if p ∈ G i then z else 0) (rows p hp)).trans ?_
    change (∑ i ∈ A, if p ∈ G i then (1 : ℝ) / h else 0) = 1
    rw [← sum_filter (s := A) (fun i => p ∈ G i) (fun _ => (1 : ℝ) / h),
      sum_const, nsmul_eq_mul, freq p hp, ← mul_div_assoc, mul_one, div_self ph.ne']
  · refine (extendSum sub w b (fun _ z => z) total).trans ?_
    change (∑ _i ∈ A, (1 : ℝ) / h) = (A.card : ℝ) / h
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  · have two : b + b = 2 / (h : ℝ) := by
      unfold b
      rw [← two_mul, ← mul_div_assoc, mul_one]
    have keep : (L.filter fun i => w i = b + b) ⊆
        A.filter (fun i => (G i ∩ U).card = d ∧ x i = 2 / (h : ℝ)) := by
      intro i hi
      obtain ⟨hil, hw⟩ := mem_filter.mp hi
      have di : (G i ∩ U).card = d := (mem_filter.mp hil).2
      refine mem_filter.mpr ⟨sub hil, di, ?_⟩
      change (if i ∈ L then w i else b) = _
      rw [ite_eq_left hil, hw, two]
    exact many.trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 (card_le_card keep)))

end RoundReflect
