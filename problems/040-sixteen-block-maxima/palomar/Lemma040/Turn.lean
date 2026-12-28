module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

private theorem extend_labels {u : Nat → Nat} (h : Set.BijOn u (range 16) (range 16)) :
    ∃ e : Equiv.Perm Nat, fixes e ∧ ∀ i < 16, e i = u i := by
  let f : Nat → Nat := fun i => if i < 16 then u i else i
  have inside (i : Nat) (hi : i < 16) : f i = u i := by simp [f,hi]
  have outside (i : Nat) (hi : ¬i < 16) : f i = i := by simp [f,hi]
  have small (i : Nat) (hi : i < 16) : f i < 16 := by
    rw [inside i hi]
    exact mem_range.mp (h.1 (mem_range.mpr hi))
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      by_cases hi : i < 16
      · by_cases hj : j < 16
        · rw [inside i hi, inside j hj] at eq
          exact h.2.1 (mem_range.mpr hi) (mem_range.mpr hj) eq
        · have lt := small i hi
          rw [eq, outside j hj] at lt
          exact (hj lt).elim
      · by_cases hj : j < 16
        · have lt := small j hj
          rw [← eq, outside i hi] at lt
          exact (hi lt).elim
        · rw [outside i hi, outside j hj] at eq
          exact eq
    · intro j
      by_cases hj : j < 16
      · obtain ⟨i, hi, eq⟩ := h.2.2 (mem_range.mpr hj)
        exact ⟨i, (inside i (mem_range.mp hi)).trans eq⟩
      · exact ⟨j, outside j hj⟩
  exact ⟨Equiv.ofBijective f bij, fun i hi => outside i (Nat.not_lt.mpr hi), inside⟩

/-- One permutation acts on every mask and every copied family simultaneously.
The action is only on the sixteen labels, even for masks with high bits. -/
theorem turn {p : List Nat} (hp : validPerm p = true) :
    ∃ e : Equiv.Perm Nat, fixes e ∧
      (∀ x : Nat, (Column.cells x).image e = Column.cells (move p x)) ∧
      (∀ xs ys, Copies p xs ys → send e (fam xs) = fam ys) := by
  obtain ⟨e, fixed, inside⟩ := extend_labels (validPerm_bijOn hp)
  have act (x : Nat) :
      (cells x).image e = (cells x).image (fun i : Nat => p[i]?.getD 16) := by
    apply Finset.image_congr
    intro i hi
    exact inside i (mem_cells.mp hi).1
  refine ⟨e, fixed, fun x => (act x).trans (move_cells hp x).symm, ?_⟩
  intro xs ys cp
  apply Finset.ext
  intro S
  rw [in_fam (xs := ys), cp S, send, Finset.mem_image]
  constructor
  · rintro ⟨T, ht, eq⟩
    obtain ⟨x, hx, rfl⟩ := in_fam.mp ht
    exact ⟨x, hx, (act x).symm.trans eq⟩
  · rintro ⟨x, hx, eq⟩
    exact ⟨cells x, in_fam.mpr ⟨x, hx, rfl⟩, (act x).trans eq⟩

end Heavy.Global
