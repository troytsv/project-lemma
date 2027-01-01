import PairSingle

/-!
The last two free positions form a graph. An edge in E still contains
all of A. A free point of degree k - 1 always exists. At any such point
only the pairs of its closed neighborhood need to be tested.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α] {V A B : Finset α}
  {E C : Family α} {k : ℕ} {x : α}

/-- A together with x and all its neighbors, on the original labels. -/
def pairBlock (V A : Finset α) (E : Family α) (x : α) : Finset α :=
  insert x A ∪ V.filter (fun y => insert y (insert x A) ∈ E)

/-- The edges through x are exactly the one-label extensions of A and x
inside the proposed block. This count includes degree zero. -/
theorem pairBlock_card (he : E ⊆ faces V A 2) (hx : x ∈ V \ A) :
    (pairBlock V A E x).card = A.card + 1 + (star E x).card := by
  have xa := (mem_sdiff.mp hx).2
  have inc : insert x A ⊆ pairBlock V A E x := subset_union_left
  have rows : star E x = faces (pairBlock V A E x) (insert x A) 1 := by
    ext T
    constructor
    · intro h
      obtain ⟨te, xt⟩ := mem_filter.mp h
      have f : T ∈ faces V (insert x A) 1 := (next_face xa).mpr ⟨he te, xt⟩
      obtain ⟨tv, it, ct⟩ := mem_faces.mp f
      refine mem_faces.mpr ⟨?_, it, ct⟩
      obtain ⟨y, _, eq⟩ := exists_eq_insert_iff.mpr ⟨it, ct.symm⟩
      rw [← eq] at tv te ⊢
      exact insert_subset_iff.mpr ⟨mem_union.mpr (Or.inr
        (mem_filter.mpr ⟨(insert_subset_iff.mp tv).1, te⟩)), inc⟩
    · intro h
      obtain ⟨tb, it, ct⟩ := mem_faces.mp h
      obtain ⟨y, yi, eq⟩ := exists_eq_insert_iff.mpr ⟨it, ct.symm⟩
      rw [← eq] at tb ⊢
      have yb := (insert_subset_iff.mp tb).1
      have adj := (mem_filter.mp ((mem_union.mp yb).resolve_left yi)).2
      exact mem_filter.mpr ⟨adj, mem_insert_of_mem (mem_insert_self _ _)⟩
  rw [rows, card_faces inc, Nat.choose_one_right]
  have low := card_le_card inc
  have size := card_insert_of_notMem xa
  omega

/-- At the test degree the block has exactly k free labels. -/
theorem pairBlock_face (ha : A ⊆ V) (hk : 2 < k) (he : E ⊆ faces V A 2)
    (hx : x ∈ V \ A) (degree : (star E x).card = k - 1) :
    pairBlock V A E x ∈ faces V A k := by
  have iv : insert x A ⊆ V := insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1, ha⟩
  have inc : insert x A ⊆ pairBlock V A E x := subset_union_left
  refine mem_faces.mpr ⟨union_subset iv (filter_subset _ _), (subset_insert x A).trans inc, ?_⟩
  rw [pairBlock_card he hx, degree]
  omega

/-- Without a test point, no_critical would split E. But a point of
one block outside the other would then have exactly the test degree. -/
theorem pair_point (ha : A ⊆ V) (hk : 2 < k) (he : E ⊆ faces V A 2)
    (mass : E.card = 2 * k.choose 2) (checks : Checks V A k 2 1 E) :
    ∃ x ∈ V \ A, (star E x).card = k - 1 := by
  by_contra bad
  have none : ∀ x ∈ V \ A, (star E x).card ≠ 1 * (k - 1).choose 1 := by
    intro x hx h
    rw [Nat.one_mul, Nat.choose_one_right] at h
    exact bad ⟨x, hx, h⟩
  obtain ⟨C, s, _⟩ := no_critical ha (le_refl 2) hk he mass checks none
  obtain ⟨B, D, ne, rfl⟩ := card_eq_two.mp s.size
  have hb : B ∈ faces V A k := s.blocks (mem_insert_self _ _)
  have hd : D ∈ faces V A k := s.blocks (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨bv, _, cb⟩ := mem_faces.mp hb
  obtain ⟨_, ad, cd⟩ := mem_faces.mp hd
  have miss : ¬ B ⊆ D := fun h => ne (eq_of_subset_of_card_le h (cd.trans cb.symm).le)
  obtain ⟨z, zb, zd⟩ := Finset.not_subset.mp miss
  have za : z ∉ A := fun h => zd (ad h)
  have zv := bv zb
  have hi : insert z A ∈ faces V A 1 := mem_faces.mpr
    ⟨insert_subset_iff.mpr ⟨zv, ha⟩, subset_insert _ _, card_insert_of_notMem za⟩
  have alone : star {B, D} z = {B} := by
    ext U
    simp only [star, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, zu⟩
      exact h.resolve_right (fun e => zd (e ▸ zu))
    · rintro rfl
      exact ⟨Or.inl rfl, zb⟩
  have count := (PairGlobal.restrict_split s he hi (by omega) (by omega)).2
  rw [load_insert he, load_insert s.blocks, alone, card_singleton] at count
  exact none z (mem_sdiff.mpr ⟨zv, za⟩) count

/-- Every solution contains the specific proposed block, with no choice
of ordering for the two members of the solution. -/
theorem pairBlock_forced (hk : 2 < k) (he : E ⊆ faces V A 2)
    (hx : x ∈ V \ A) (degree : (star E x).card = k - 1)
    (s : Solves V A k 2 2 E C) : pairBlock V A E x ∈ C := by
  obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (star E x).card by omega)
  obtain ⟨te, xt⟩ := mem_filter.mp ht
  obtain ⟨D, hd, td⟩ := (s.hit (he te)).mp te
  obtain ⟨dv, ad, cd⟩ := mem_faces.mp (s.blocks hd)
  have inc : insert x A ⊆ D := insert_subset_iff.mpr ⟨td xt, ad⟩
  have sub : D ⊆ pairBlock V A E x := by
    intro y yd
    by_cases yi : y ∈ insert x A
    · exact mem_union.mpr (Or.inl yi)
    have row : insert y (insert x A) ⊆ D := insert_subset_iff.mpr ⟨yd, inc⟩
    have face : insert y (insert x A) ∈ faces V A 2 := by
      refine mem_faces.mpr ⟨row.trans dv, (subset_insert x A).trans (subset_insert _ _), ?_⟩
      rw [card_insert_of_notMem yi, card_insert_of_notMem (mem_sdiff.mp hx).2]
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨dv yd, (s.hit face).mpr ⟨D, hd, row⟩⟩))
  have eq : D = pairBlock V A E x := eq_of_subset_of_card_le sub (by
    rw [pairBlock_card he hx, degree, cd]
    omega)
  rw [← eq]
  exact hd

/-- Removing any supported block leaves exactly one unit. The residual
point divisors follow by subtracting its shadow. -/
private theorem split_supported_pair (ha : A ⊆ V) (hk : 2 < k) (he : E ⊆ faces V A 2)
    (mass : E.card = 2 * k.choose 2) (checks : Checks V A k 2 1 E)
    (hb : B ∈ faces V A k) (full : faces B A 2 ⊆ E) :
    ∃! C, Solves V A k 2 2 E C := by
  obtain ⟨bv, ab, cb⟩ := mem_faces.mp hb
  let R := E \ faces B A 2
  have hr : R ⊆ faces V A 2 := fun _ h => he (mem_sdiff.mp h).1
  have mr : R.card = 1 * k.choose 2 := by
    unfold R
    rw [card_sdiff_of_subset full, card_faces ab, cb, Nat.add_sub_cancel_left, mass]
    omega
  have cr : Checks V A k 2 1 R := by
    intro i lo hi
    have eq : i = 1 := by omega
    subst i
    exact subtract_shadow hk hb full (checks 1 (le_refl _) (le_refl _))
  obtain ⟨X, s⟩ := anchored V 1 A k 2 R ha hk.le (by omega) hr mr cr
  have fresh : B ∉ X := by
    intro old
    obtain ⟨T, at', tb, ct⟩ := exists_subsuperset_card_eq ab
      (show A.card ≤ A.card + 2 by omega) (by omega)
    have row : T ∈ faces B A 2 := mem_faces.mpr ⟨tb, at', ct⟩
    have tr : T ∈ R := (s.hit (faces_mono bv row)).mpr ⟨B, old, tb⟩
    exact (mem_sdiff.mp tr).2 row
  have sol : Solves V A k 2 2 E (insert B X) := by
    refine exact_rows (C := insert B X) (insert_subset_iff.mpr ⟨hb, s.blocks⟩) ?_ he mass ?_
    · rw [card_insert_of_notMem fresh, s.size]
    · intro T te
      by_cases tb : T ⊆ B
      · exact ⟨B, mem_insert_self _ _, tb⟩
      have tr : T ∈ R := mem_sdiff.mpr ⟨te, fun h => tb (mem_faces.mp h).1⟩
      obtain ⟨D, hd, td⟩ := (s.hit (he te)).mp tr
      exact ⟨D, mem_insert_of_mem hd, td⟩
  exact ⟨insert B X, sol, fun _ h => unique hk.le (le_refl _) h sol⟩

/-- Choose any free label of degree k - 1. The proposed block has size
A.card + k by pairBlock_face. Testing its pairs decides the split. -/
theorem pair_end (ha : A ⊆ V) (hk : 2 < k) (he : E ⊆ faces V A 2)
    (mass : E.card = 2 * k.choose 2) (checks : Checks V A k 2 1 E)
    (hx : x ∈ V \ A) (degree : (star E x).card = k - 1) :
    (∃! C, Solves V A k 2 2 E C) ↔ faces (pairBlock V A E x) A 2 ⊆ E := by
  constructor
  · rintro ⟨C, s, _⟩
    have inC := pairBlock_forced hk he hx degree s
    intro T ht
    have bv := (mem_faces.mp (s.blocks inC)).1
    exact (s.hit (faces_mono bv ht)).mpr ⟨_, inC, (mem_faces.mp ht).1⟩
  · exact split_supported_pair ha hk he mass checks (pairBlock_face ha hk he hx degree)

end SimpleLeave
