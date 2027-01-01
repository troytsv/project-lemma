import TwentyBase

namespace Twenty

open Finset

/-- After removing a quartet of full points and all rows meeting it, each
remaining row contains exactly two of the original degree-eleven points. -/
theorem avoid_quartet {C : Family} (h : Near C) (stars : ∀ x ∈ fullPts C, Star C x)
    {S : Row} (q : Quartet C S) {B : Row} (hb : B ∈ C) (avoid : Disjoint S B) :
    (lows C ∩ B).card = 2 := by
  -- Count each row twice, either as a survivor or by its two visits to S.
  have balance : ∀ F : Family, F ⊆ C →
      (F.filter (fun D => Disjoint S D)).card * 2 +
        (∑ x ∈ S, (through F x).card) = F.card * 2 := by
    intro F sub
    have charge : ∀ D ∈ F, (if Disjoint S D then 2 else 0) + (S ∩ D).card = 2 := by
      intro D hd
      by_cases miss : Disjoint S D
      · rw [ite_eq_left miss, Finset.disjoint_iff_inter_eq_empty.mp miss, card_empty]
      obtain ⟨x, xs, xd⟩ := Finset.not_disjoint_iff.mp miss
      have one := (stars x (q.full xs)).one D (mem_through.mpr ⟨sub hd, xd⟩)
      have no : x ∉ highs C x ∩ D := fun hx => (high_mem.mp (mem_inter.mp hx).1).1 rfl
      rw [ite_eq_right miss, ← q.same x xs, groupAt, Finset.insert_inter_of_mem xd,
        card_insert_of_notMem no, one]
    have t : (∑ D ∈ F, ((if Disjoint S D then 2 else 0) + (S ∩ D).card)) =
        ∑ _ ∈ F, (2 : ℕ) := sum_congr rfl charge
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
      Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at t
    rw [incidences]
    exact t
  let R := C.filter (fun D => Disjoint S D)
  have subR : R ⊆ C := Finset.filter_subset (fun D => Disjoint S D) C
  -- The quartet has 48 visits, accounting for 24 of the 39 rows.
  have size : R.card = 15 := by
    have full : ∀ x ∈ S, (through C x).card = 12 := fun _ hx => full_mem.mp (q.full hx)
    have t := balance C (Finset.Subset.refl C)
    rw [sum_congr rfl full, sum_const, Nat.nsmul_eq_mul, q.size, h.rows] at t
    change R.card * 2 + 4 * 12 = 39 * 2 at t
    omega
  -- Apply the same count inside a point link. Each exterior point loses six rows.
  have loss : ∀ z, z ∉ S → (through R z).card + 6 = (through C z).card := by
    intro z hz
    have cross : ∀ x ∈ S, (through (through C z) x).card = 3 := by
      intro x hx
      change coDeg C z x = 3
      rw [co_symm C z x]
      apply (stars x (q.full hx)).outside z
      rw [q.same x hx]
      exact hz
    have swap : (through C z).filter (fun D => Disjoint S D) = through R z :=
      Finset.filter_comm (fun D : Row => z ∈ D) (fun D => Disjoint S D) C
    have t := balance (through C z) (Finset.filter_subset (fun D : Row => z ∈ D) C)
    rw [swap, sum_congr rfl cross, sum_const, Nat.nsmul_eq_mul, q.size] at t
    omega
  -- Each other survivor meets D in at most two points. Count D itself separately.
  have lower : ∀ D ∈ R, 2 ≤ (lows C ∩ D).card := by
    intro D hd
    have six := h.legal.1 D (subR hd)
    have away : Disjoint S D := (mem_filter.mp hd).2
    have localCount : ∀ z ∈ D,
        (through R z).card + (if z ∈ lows C then 1 else 0) = 6 := by
      intro z hz
      have t := loss z (Finset.disjoint_right.mp away hz)
      by_cases low : z ∈ lows C
      · have lo : (through C z).card = 11 := low_mem.mp low
        rw [ite_eq_left low]
        omega
      · have hi : (through C z).card = 12 :=
          (h.spread z).resolve_left (fun lo => low (low_mem.mpr lo))
        rw [ite_eq_right low]
        omega
    have eq : D.filter (fun z => z ∈ lows C) = lows C ∩ D := by
      ext z
      simp only [mem_filter, mem_inter, and_comm]
    have mass : (∑ z ∈ D, ((through R z).card + (if z ∈ lows C then 1 else 0))) =
        ∑ _ ∈ D, (6 : ℕ) := sum_congr rfl localCount
    rw [sum_add_distrib, incidences, ← sum_filter, eq, sum_const, sum_const,
      Nat.nsmul_eq_mul, Nat.mul_one, Nat.nsmul_eq_mul] at mass
    have diag : (∑ A ∈ R.erase D, (D ∩ A).card) + (D ∩ D).card =
        ∑ A ∈ R, (D ∩ A).card := sum_erase_add R (fun A => (D ∩ A).card) hd
    rw [← diag, Finset.inter_self, six] at mass
    have pair : ∀ A ∈ R.erase D, (D ∩ A).card ≤ 2 := by
      intro A ha
      obtain ⟨ne, ar⟩ := mem_erase.mp ha
      exact h.legal.2 D (subR hd) A (subR ar) ne.symm
    have bound := sum_le_sum pair
    rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem hd, size] at bound
    omega
  -- The six low points each occur five times. All fifteen inequalities are tight.
  have five : ∀ z ∈ lows C, (through R z).card = 5 := by
    intro z hz
    have lo : (through C z).card = 11 := low_mem.mp hz
    have outside : z ∉ S := by
      intro zs
      have hi : (through C z).card = 12 := full_mem.mp (q.full zs)
      omega
    have t := loss z outside
    omega
  have total : (∑ _ ∈ R, (2 : ℕ)) = ∑ D ∈ R, (lows C ∩ D).card := by
    rw [← incidences, sum_congr rfl five, sum_const, sum_const,
      Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, size, h.six]
  have br : B ∈ R := mem_filter.mpr ⟨hb, avoid⟩
  exact ((sum_eq_sum_iff_of_le lower).mp total B br).symm

end Twenty
